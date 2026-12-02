import UniqueGames.LongCode.Verifier

/-!
# Completeness of the composed long-code verifier

This file defines the honest proof family of the composed `q`-ary long-code verifier and proves
its completeness bound:

* honest dictator proofs on the right side (`longCodeHonestFamily`),
* the induced left-cloud label profile `p_{u,i}` (`longCodeNeighborProfile`),
* the exact formula for the cloud fibers of an honest proof family
  (`longCodeCloudFiber_honest_eq_profile`),
* the resulting verifier-acceptance formula and lower bound from average local satisfaction.

For `0 ≤ ρ` and `η ≤ 1`, average local satisfaction at least `1 - η` gives acceptance at least
`1/q + ρ * (1 - 1/q) * (1 - η)^2`
(`longCodeVerifierAcceptance_honest_ge_of_localSatProb_avg_ge`).
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The function `x ↦ ∑ i, p i · 1[x i = a]`, the `a`-fiber of a mixture of dictators with
weights `p`. -/
def longCodeProfileFiber
    {q R : ℕ} [NeZero q] (p : Fin R → ℝ) (a : LongCodeValue q) : LongCodeRealFunc q R :=
  fun x => ∑ i : Fin R, p i * (if x i = a then 1 else 0)

/-- The probability, for `x` uniform and `y` drawn from the `ρ`-noise kernel around `x`, that
`x i = y j`. -/
def longCodeCoordPairAcceptance
    {q R : ℕ} [NeZero q] (ρ : ℝ) (i j : Fin R) : ℝ :=
  Probability.avg fun x : LongCodePoint q R =>
    ∑ y : LongCodePoint q R,
      longCodeKernel (q := q) (R := R) ρ x y * (if x i = y j then 1 else 0)

/-- The acceptance expression `∑_a ⟨f_a, T_ρ f_a⟩` for the profile fibers
`f_a = longCodeProfileFiber p a`. -/
def longCodeProfileAcceptance
    {q R : ℕ} [NeZero q] (ρ : ℝ) (p : Fin R → ℝ) : ℝ :=
  ∑ a : LongCodeValue q,
    longCodeInner (q := q) (R := R) (longCodeProfileFiber (q := q) p a)
      (longCodeNoise (q := q) (R := R) ρ (longCodeProfileFiber (q := q) p a))

/-- The honest proof family: each right vertex `v` is given the dictator of its label
`labV v`. -/
def longCodeHonestFamily
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (labV : G.V → Fin R) : LongCodeProofFamily (q := q) G :=
  fun v => longCodeDictator (q := q) (R := R) (labV v)

/-- The label profile `p_{u,i}` of the left vertex `u`: the fraction of neighbours `k` whose label,
pulled back through the edge permutation `G.edgePerm u k`, equals `i`. -/
def longCodeNeighborProfile
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (labV : G.V → Fin R) (u : G.U) (i : Fin R) : ℝ :=
  Probability.avg fun k : Fin D =>
    if (G.edgePerm u k).symm (labV (G.edgeVertex u k)) = i then 1 else 0

/-- The local satisfaction probability at `u`: the fraction of edges at `u` whose constraint is
satisfied by the labels `labU u` and `labV`. -/
def longCodeLocalSatProb
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (labU : G.U → Fin R) (labV : G.V → Fin R) (u : G.U) : ℝ :=
  longCodeNeighborProfile (q := q) G labV u (labU u)

theorem sum_longCodeValueIndicators_eq_eq
    {q : ℕ} [NeZero q] (u v : LongCodeValue q) :
    ∑ a : LongCodeValue q, (if u = a then 1 else 0 : ℝ) * (if v = a then 1 else 0)
      =
    (if u = v then 1 else 0 : ℝ) := by
  by_cases huv : u = v
  · rw [ite_eq_left huv]
    rw [Finset.sum_eq_single u]
    · simp [huv]
    · intro a _ hau
      have hva : v ≠ a := by
        simpa [huv, eq_comm] using hau
      simp [hva]
    · intro h
      exfalso
      exact h (Finset.mem_univ u)
  · rw [ite_eq_right huv]
    rw [Finset.sum_eq_zero]
    intro a _
    by_cases hua : u = a
    · have hva : v ≠ a := by
        intro hva
        apply huv
        calc
          u = a := hua
          _ = v := hva.symm
      simp [hua, hva]
    · simp [hua]

theorem longCodeFiber_dictator_eq_indicator
    {q R : ℕ} [NeZero q] (i : Fin R) (a : LongCodeValue q)
    (x : LongCodePoint q R) :
    longCodeFiber (longCodeDictator (q := q) (R := R) i) a x
      =
    if x i = a then 1 else 0 := by
  unfold longCodeFiber longCodeDictator
  rfl

theorem sum_longCodeNeighborProfile_eq_one
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D)
    (labV : G.V → Fin R) (u : G.U) :
    ∑ i : Fin R, longCodeNeighborProfile (q := q) G labV u i = 1 := by
  calc
    ∑ i : Fin R, longCodeNeighborProfile (q := q) G labV u i
        = Probability.avg (fun k : Fin D =>
            ∑ i : Fin R,
              if (G.edgePerm u k).symm (labV (G.edgeVertex u k)) = i then 1 else 0) := by
            simpa [longCodeNeighborProfile] using
              sum_avg_eq_avg_sum
                (f := fun i (k : Fin D) =>
                  if (G.edgePerm u k).symm (labV (G.edgeVertex u k)) = i then 1 else 0)
    _ = Probability.avg (fun _ : Fin D => (1 : ℝ)) := by
          apply avg_congr
          intro k
          rw [Finset.sum_eq_single ((G.edgePerm u k).symm (labV (G.edgeVertex u k)))]
          · simp
          · intro i _ hi
            simpa [eq_comm] using hi
          · intro h
            exfalso
            exact h (Finset.mem_univ _)
    _ = 1 := by
          simpa using (avg_const (α := Fin D) (c := (1 : ℝ)))

/-- For the honest proof family, the cloud fiber of `u` at value `a` is the profile fiber
`x ↦ ∑ i, p_{u,i} · 1[x i = a]`. -/
theorem longCodeCloudFiber_honest_eq_profile
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (labV : G.V → Fin R) (u : G.U) (a : LongCodeValue q) (x : LongCodePoint q R) :
    longCodeCloudFiber (q := q) G (longCodeHonestFamily (q := q) G labV) u a x
      =
    ∑ i : Fin R, longCodeNeighborProfile (q := q) G labV u i * (if x i = a then 1 else 0) := by
  calc
    longCodeCloudFiber (q := q) G (longCodeHonestFamily (q := q) G labV) u a x
        = Probability.avg (fun k : Fin D =>
            ∑ i : Fin R,
              (if (G.edgePerm u k).symm (labV (G.edgeVertex u k)) = i then 1 else 0) *
                (if x i = a then 1 else 0)) := by
            unfold longCodeCloudFiber longCodeHonestFamily
            apply avg_congr
            intro k
            have hsingle :
                longCodeFiber
                    (longCodeDictator (q := q) (R := R) (labV (G.edgeVertex u k))) a
                    (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x)
                  =
                if x ((G.edgePerm u k).symm (labV (G.edgeVertex u k))) = a then 1 else 0 := by
                  rw [longCodeFiber_dictator_eq_indicator]
                  simp [longCodePermutePoint]
                  rfl
            rw [hsingle]
            rw [Finset.sum_eq_single ((G.edgePerm u k).symm (labV (G.edgeVertex u k)))]
            · simp
            · intro i _ hi
              have hneq : ¬(G.edgePerm u k).symm (labV (G.edgeVertex u k)) = i := by
                simpa [eq_comm] using hi
              by_cases hxi : x i = a <;> simp [hneq, hxi]
            · intro h
              exfalso
              exact h (Finset.mem_univ _)
    _ = ∑ i : Fin R, longCodeNeighborProfile (q := q) G labV u i * (if x i = a then 1 else 0) := by
          calc
            Probability.avg (fun k : Fin D =>
                ∑ i : Fin R,
                  (if (G.edgePerm u k).symm (labV (G.edgeVertex u k)) = i then 1 else 0) *
                    (if x i = a then 1 else 0))
                =
              ∑ i : Fin R,
                Probability.avg (fun k : Fin D =>
                  (if (G.edgePerm u k).symm (labV (G.edgeVertex u k)) = i then 1 else 0) *
                    (if x i = a then 1 else 0)) := by
                      symm
                      simpa using
                        sum_avg_eq_avg_sum
                          (f := fun i (k : Fin D) =>
                            (if (G.edgePerm u k).symm (labV (G.edgeVertex u k)) = i then 1 else 0) *
                              (if x i = a then 1 else 0))
            _ =
              ∑ i : Fin R,
                longCodeNeighborProfile (q := q) G labV u i * (if x i = a then 1 else 0) := by
                  refine Finset.sum_congr rfl ?_
                  intro i hi
                  unfold longCodeNeighborProfile
                  by_cases hxi : x i = a
                  · simp [hxi, Probability.avg]
                  · simp [hxi, Probability.avg]

theorem longCodeCloudFiber_honest_eq_profileFiber
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (labV : G.V → Fin R) (u : G.U) (a : LongCodeValue q) :
    longCodeCloudFiber (q := q) G (longCodeHonestFamily (q := q) G labV) u a
      =
    longCodeProfileFiber (q := q) (longCodeNeighborProfile (q := q) G labV u) a := by
  funext x
  simp [longCodeProfileFiber, longCodeCloudFiber_honest_eq_profile]

theorem longCodeCoordPairAcceptance_same
    {q R : ℕ} [NeZero q] (ρ : ℝ) (i : Fin R) :
    longCodeCoordPairAcceptance (q := q) (R := R) ρ i i
      =
    ρ + (1 - ρ) / q := by
  symm
  rw [← longCodeAcceptance_dictator_eq (q := q) (R := R) ρ i]
  unfold longCodeCoordPairAcceptance longCodeAcceptance
  apply avg_congr
  intro x
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hxy : x i = y i <;> simp [longCodeDictator, hxy]

theorem avg_longCodeCoordKernel_eq_inv
    {q : ℕ} [NeZero q] (ρ : ℝ) (t : LongCodeValue q) :
    Probability.avg (fun a : LongCodeValue q => longCodeCoordKernel (q := q) ρ t a) = 1 / q := by
  unfold Probability.avg
  simp [sum_longCodeCoordKernel_eq_one, ZMod.card]

theorem longCodeCoordPairAcceptance_distinct
    {q R : ℕ} [NeZero q] (ρ : ℝ) {i j : Fin R} (hij : i ≠ j) :
    longCodeCoordPairAcceptance (q := q) (R := R) ρ i j = 1 / q := by
  let e : LongCodePoint q R ≃
      (LongCodeValue q) × ({k : Fin R // k ≠ j} → LongCodeValue q) :=
    Equiv.piSplitAt j (fun _ : Fin R => ZMod q)
  calc
    longCodeCoordPairAcceptance (q := q) (R := R) ρ i j
        =
      Probability.avg (fun p : LongCodeValue q × ({k : Fin R // k ≠ j} → LongCodeValue q) =>
        longCodeCoordKernel (q := q) ρ (p.2 ⟨i, hij⟩) p.1) := by
          unfold longCodeCoordPairAcceptance
          exact avg_equiv e
            (fun x : LongCodePoint q R =>
              ∑ y : LongCodePoint q R,
                longCodeKernel (q := q) (R := R) ρ x y * (if x i = y j then 1 else 0))
            (fun p : LongCodeValue q × ({k : Fin R // k ≠ j} → LongCodeValue q) =>
              longCodeCoordKernel (q := q) ρ (p.2 ⟨i, hij⟩) p.1) (by
                intro x
                simpa [e, longCodeCoordKernel, eq_comm] using
                  (sum_longCodeKernel_mul_singleFiber (q := q) (R := R) ρ x j (x i)).symm
              )
    _ =
      Probability.avg (fun r : ({k : Fin R // k ≠ j} → LongCodeValue q) =>
        Probability.avg (fun a : LongCodeValue q =>
          longCodeCoordKernel (q := q) ρ (r ⟨i, hij⟩) a)) := by
            let h : ({k : Fin R // k ≠ j} → LongCodeValue q) → LongCodeValue q → ℝ :=
              fun r a => longCodeCoordKernel (q := q) ρ (r ⟨i, hij⟩) a
            calc
              Probability.avg (fun p : LongCodeValue q × ({k : Fin R // k ≠ j} → LongCodeValue q) =>
                longCodeCoordKernel (q := q) ρ (p.2 ⟨i, hij⟩) p.1)
                  =
                Probability.avg (fun p : ({k : Fin R // k ≠ j} → LongCodeValue q) × LongCodeValue q =>
                  h p.1 p.2) := by
                    exact avg_equiv (Equiv.prodComm (LongCodeValue q) ({k : Fin R // k ≠ j} → LongCodeValue q))
                      (fun p : LongCodeValue q × ({k : Fin R // k ≠ j} → LongCodeValue q) =>
                        longCodeCoordKernel (q := q) ρ (p.2 ⟨i, hij⟩) p.1)
                      (fun p : ({k : Fin R // k ≠ j} → LongCodeValue q) × LongCodeValue q =>
                        h p.1 p.2)
                      (fun _ => rfl)
              _ = Probability.avg (fun r : ({k : Fin R // k ≠ j} → LongCodeValue q) =>
                    Probability.avg (fun a : LongCodeValue q => h r a)) := by
                    simpa [h] using (avg_avg_eq_avg_prod (f := h)).symm
    _ = Probability.avg (fun _ : ({k : Fin R // k ≠ j} → LongCodeValue q) => (1 / q : ℝ)) := by
          apply avg_congr
          intro r
          exact avg_longCodeCoordKernel_eq_inv (q := q) ρ (r ⟨i, hij⟩)
    _ = 1 / q := by
          simpa using (avg_const (α := ({k : Fin R // k ≠ j} → LongCodeValue q)) (c := (1 / q : ℝ)))

theorem sum_longCodeProfileFiber_mul_eq
    {q R : ℕ} [NeZero q] (p : Fin R → ℝ)
    (x y : LongCodePoint q R) :
    ∑ a : LongCodeValue q,
      longCodeProfileFiber (q := q) p a x * longCodeProfileFiber (q := q) p a y
      =
    ∑ i : Fin R, ∑ j : Fin R, p i * p j * (if x i = y j then 1 else 0 : ℝ) := by
  unfold longCodeProfileFiber
  calc
    ∑ a : LongCodeValue q,
      (∑ i : Fin R, p i * (if x i = a then 1 else 0)) *
        (∑ j : Fin R, p j * (if y j = a then 1 else 0))
        =
      ∑ a : LongCodeValue q,
        ∑ i : Fin R, ∑ j : Fin R,
          (p i * (if x i = a then 1 else 0)) * (p j * (if y j = a then 1 else 0)) := by
            refine Finset.sum_congr rfl ?_
            intro a ha
            rw [Finset.sum_mul_sum]
    _ =
      ∑ i : Fin R, ∑ j : Fin R,
        ∑ a : LongCodeValue q,
          (p i * (if x i = a then 1 else 0)) * (p j * (if y j = a then 1 else 0)) := by
            rw [Finset.sum_comm]
            congr 1
            ext i
            rw [Finset.sum_comm]
    _ =
      ∑ i : Fin R, ∑ j : Fin R,
        p i * p j * ∑ a : LongCodeValue q,
          (if x i = a then 1 else 0 : ℝ) * (if y j = a then 1 else 0) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            refine Finset.sum_congr rfl ?_
            intro j hj
            calc
              ∑ a : LongCodeValue q,
                  (p i * (if x i = a then 1 else 0)) * (p j * (if y j = a then 1 else 0))
                  =
                ∑ a : LongCodeValue q,
                  p i * p j * ((if x i = a then 1 else 0 : ℝ) * (if y j = a then 1 else 0)) := by
                    refine Finset.sum_congr rfl ?_
                    intro a ha
                    ring
              _ =
                p i * p j * ∑ a : LongCodeValue q,
                  (if x i = a then 1 else 0 : ℝ) * (if y j = a then 1 else 0) := by
                    rw [Finset.mul_sum]
    _ =
      ∑ i : Fin R, ∑ j : Fin R, p i * p j * (if x i = y j then 1 else 0 : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [sum_longCodeValueIndicators_eq_eq (q := q) (x i) (y j)]

theorem sum_offDiag_eq_sq_sub_sum_sq
    {R : ℕ} (p : Fin R → ℝ) :
    ∑ i : Fin R, ∑ j : Fin R, (if i = j then (0 : ℝ) else p i * p j)
      =
    (∑ i : Fin R, p i)^2 - ∑ i : Fin R, (p i)^2 := by
  have hsplit :
      ∀ i : Fin R,
        ∑ j : Fin R, p i * p j =
          p i * p i + ∑ j : Fin R, (if i = j then (0 : ℝ) else p i * p j) := by
    intro i
    calc
      ∑ j : Fin R, p i * p j
          =
        ∑ j : Fin R,
          ((if i = j then p i * p j else 0) + (if i = j then (0 : ℝ) else p i * p j)) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            by_cases hij : i = j <;> simp [hij]
      _ =
        (∑ j : Fin R, (if i = j then p i * p j else 0)) +
          ∑ j : Fin R, (if i = j then (0 : ℝ) else p i * p j) := by
            rw [Finset.sum_add_distrib]
      _ = p i * p i + ∑ j : Fin R, (if i = j then (0 : ℝ) else p i * p j) := by
            simp
  calc
    ∑ i : Fin R, ∑ j : Fin R, (if i = j then (0 : ℝ) else p i * p j)
        =
      ∑ i : Fin R, ((∑ j : Fin R, p i * p j) - (p i)^2) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          linarith [hsplit i]
    _ = (∑ i : Fin R, ∑ j : Fin R, p i * p j) - ∑ i : Fin R, (p i)^2 := by
          rw [Finset.sum_sub_distrib]
    _ = (∑ i : Fin R, p i)^2 - ∑ i : Fin R, (p i)^2 := by
          congr 1
          calc
            ∑ i : Fin R, ∑ j : Fin R, p i * p j
                = ∑ i : Fin R, p i * ∑ j : Fin R, p j := by
                    refine Finset.sum_congr rfl ?_
                    intro i hi
                    rw [Finset.mul_sum]
            _ = ∑ i : Fin R, (∑ j : Fin R, p j) * p i := by
                    refine Finset.sum_congr rfl ?_
                    intro i hi
                    ring
            _ = (∑ j : Fin R, p j) * ∑ i : Fin R, p i := by
                    rw [Finset.mul_sum]
            _ = (∑ i : Fin R, p i)^2 := by
                    rw [pow_two]

theorem avg_sq_ge_sq_avg
    {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    Probability.avg (fun x => (f x)^2) ≥ (Probability.avg f)^2 := by
  have hcard_pos : 0 < (Fintype.card α : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hmain :
      (∑ x : α, f x)^2 / (Fintype.card α : ℝ)
        ≤
      ∑ x : α, (f x)^2 := by
    simpa using
      (Finset.sq_sum_div_le_sum_sq_div (s := Finset.univ) (f := f)
        (g := fun _ : α => (1 : ℝ))
        (by intro x hx; positivity))
  have havg_sq :
      (Probability.avg f)^2 = (∑ x : α, f x)^2 / (Fintype.card α : ℝ)^2 := by
    unfold Probability.avg
    field_simp [hcard_ne]
  calc
    (Probability.avg f)^2 = (∑ x : α, f x)^2 / (Fintype.card α : ℝ)^2 := havg_sq
    _ ≤ (∑ x : α, (f x)^2) / (Fintype.card α : ℝ) := by
          have := div_le_div_of_nonneg_right hmain (le_of_lt hcard_pos)
          simpa [pow_two, hcard_ne, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using this
    _ = Probability.avg (fun x => (f x)^2) := by
          simp [Probability.avg]

/-- For weights `p` summing to `1`, the profile acceptance is `1/q + ρ (1 - 1/q) ∑ p_i²`. -/
theorem longCodeProfileAcceptance_eq
    {q R : ℕ} [NeZero q] (ρ : ℝ) (p : Fin R → ℝ)
    (hp_sum : ∑ i : Fin R, p i = 1) :
    longCodeProfileAcceptance (q := q) (R := R) ρ p
      =
    (1 / q) + ρ * (1 - 1 / q) * ∑ i : Fin R, (p i)^2 := by
  unfold longCodeProfileAcceptance longCodeInner longCodeNoise
  calc
    ∑ a : LongCodeValue q,
        longCodeInner (q := q) (R := R) (longCodeProfileFiber (q := q) p a)
          (longCodeNoise (q := q) (R := R) ρ (longCodeProfileFiber (q := q) p a))
      =
      Probability.avg (fun x : LongCodePoint q R =>
        ∑ a : LongCodeValue q,
          longCodeProfileFiber (q := q) p a x *
            longCodeNoise (q := q) (R := R) ρ (longCodeProfileFiber (q := q) p a) x) := by
          simpa [longCodeInner] using
            (sum_avg_eq_avg_sum
              (f := fun a => fun x : LongCodePoint q R =>
                longCodeProfileFiber (q := q) p a x *
                  longCodeNoise (q := q) (R := R) ρ (longCodeProfileFiber (q := q) p a) x))
    _ =
      Probability.avg (fun x : LongCodePoint q R =>
        ∑ y : LongCodePoint q R,
          longCodeKernel (q := q) (R := R) ρ x y *
            ∑ i : Fin R, ∑ j : Fin R,
              p i * p j * (if x i = y j then 1 else 0 : ℝ)) := by
          apply avg_congr
          intro x
          calc
            ∑ a : LongCodeValue q,
                longCodeProfileFiber (q := q) p a x *
                  longCodeNoise (q := q) (R := R) ρ (longCodeProfileFiber (q := q) p a) x
                =
              ∑ a : LongCodeValue q,
                longCodeProfileFiber (q := q) p a x *
                  ∑ y : LongCodePoint q R,
                    longCodeKernel (q := q) (R := R) ρ x y * longCodeProfileFiber (q := q) p a y := by
                    rfl
            _ =
              ∑ y : LongCodePoint q R,
                longCodeKernel (q := q) (R := R) ρ x y *
                  ∑ a : LongCodeValue q,
                    longCodeProfileFiber (q := q) p a x * longCodeProfileFiber (q := q) p a y := by
                      calc
                        ∑ a : LongCodeValue q,
                            longCodeProfileFiber (q := q) p a x *
                              ∑ y : LongCodePoint q R,
                                longCodeKernel (q := q) (R := R) ρ x y * longCodeProfileFiber (q := q) p a y
                            =
                          ∑ a : LongCodeValue q,
                            ∑ y : LongCodePoint q R,
                              longCodeProfileFiber (q := q) p a x *
                                (longCodeKernel (q := q) (R := R) ρ x y *
                                  longCodeProfileFiber (q := q) p a y) := by
                                    refine Finset.sum_congr rfl ?_
                                    intro a ha
                                    rw [← Finset.mul_sum]
                        _ =
                          ∑ y : LongCodePoint q R,
                            ∑ a : LongCodeValue q,
                              longCodeProfileFiber (q := q) p a x *
                                (longCodeKernel (q := q) (R := R) ρ x y *
                                  longCodeProfileFiber (q := q) p a y) := by
                                    rw [Finset.sum_comm]
                        _ =
                          ∑ y : LongCodePoint q R,
                            longCodeKernel (q := q) (R := R) ρ x y *
                              ∑ a : LongCodeValue q,
                                longCodeProfileFiber (q := q) p a x *
                                  longCodeProfileFiber (q := q) p a y := by
                                    refine Finset.sum_congr rfl ?_
                                    intro y hy
                                    calc
                                      ∑ a : LongCodeValue q,
                                          longCodeProfileFiber (q := q) p a x *
                                            (longCodeKernel (q := q) (R := R) ρ x y *
                                              longCodeProfileFiber (q := q) p a y)
                                          =
                                        ∑ a : LongCodeValue q,
                                          longCodeKernel (q := q) (R := R) ρ x y *
                                            (longCodeProfileFiber (q := q) p a x *
                                              longCodeProfileFiber (q := q) p a y) := by
                                                refine Finset.sum_congr rfl ?_
                                                intro a ha
                                                ring
                                      _ =
                                        longCodeKernel (q := q) (R := R) ρ x y *
                                          ∑ a : LongCodeValue q,
                                            longCodeProfileFiber (q := q) p a x *
                                              longCodeProfileFiber (q := q) p a y := by
                                                rw [Finset.mul_sum]
            _ =
              ∑ y : LongCodePoint q R,
                longCodeKernel (q := q) (R := R) ρ x y *
                  ∑ i : Fin R, ∑ j : Fin R,
                    p i * p j * (if x i = y j then 1 else 0 : ℝ) := by
                      refine Finset.sum_congr rfl ?_
                      intro y hy
                      rw [sum_longCodeProfileFiber_mul_eq (q := q) p x y]
    _ =
      ∑ i : Fin R, ∑ j : Fin R, p i * p j *
        longCodeCoordPairAcceptance (q := q) (R := R) ρ i j := by
          calc
            Probability.avg (fun x : LongCodePoint q R =>
              ∑ y : LongCodePoint q R,
                longCodeKernel (q := q) (R := R) ρ x y *
                  ∑ i : Fin R, ∑ j : Fin R,
                    p i * p j * (if x i = y j then 1 else 0 : ℝ))
                =
              ∑ i : Fin R,
                Probability.avg (fun x : LongCodePoint q R =>
                  ∑ y : LongCodePoint q R,
                    longCodeKernel (q := q) (R := R) ρ x y *
                      ∑ j : Fin R, p i * p j * (if x i = y j then 1 else 0 : ℝ)) := by
                        let h : Fin R → LongCodePoint q R → ℝ := fun i x =>
                          ∑ y : LongCodePoint q R,
                            longCodeKernel (q := q) (R := R) ρ x y *
                              ∑ j : Fin R, p i * p j * (if x i = y j then 1 else 0 : ℝ)
                        have hswap :
                            ∀ x : LongCodePoint q R,
                              (∑ i : Fin R, h i x)
                                =
                              ∑ y : LongCodePoint q R,
                                longCodeKernel (q := q) (R := R) ρ x y *
                                  ∑ i : Fin R, ∑ j : Fin R,
                                    p i * p j * (if x i = y j then 1 else 0 : ℝ) := by
                          intro x
                          calc
                            ∑ i : Fin R, h i x
                                =
                              ∑ i : Fin R,
                                ∑ y : LongCodePoint q R,
                                  longCodeKernel (q := q) (R := R) ρ x y *
                                    ∑ j : Fin R, p i * p j * (if x i = y j then 1 else 0 : ℝ) := by
                                      rfl
                            _ =
                              ∑ y : LongCodePoint q R,
                                ∑ i : Fin R,
                                  longCodeKernel (q := q) (R := R) ρ x y *
                                    ∑ j : Fin R, p i * p j * (if x i = y j then 1 else 0 : ℝ) := by
                                      rw [Finset.sum_comm]
                            _ =
                              ∑ y : LongCodePoint q R,
                                longCodeKernel (q := q) (R := R) ρ x y *
                                  ∑ i : Fin R, ∑ j : Fin R,
                                    p i * p j * (if x i = y j then 1 else 0 : ℝ) := by
                                      refine Finset.sum_congr rfl ?_
                                      intro y hy
                                      rw [← Finset.mul_sum]
                        calc
                          Probability.avg (fun x : LongCodePoint q R =>
                            ∑ y : LongCodePoint q R,
                              longCodeKernel (q := q) (R := R) ρ x y *
                                ∑ i : Fin R, ∑ j : Fin R,
                                  p i * p j * (if x i = y j then 1 else 0 : ℝ))
                              =
                            Probability.avg (fun x : LongCodePoint q R => ∑ i : Fin R, h i x) := by
                                apply avg_congr
                                intro x
                                symm
                                exact hswap x
                          _ = ∑ i : Fin R, Probability.avg (h i) := by
                                simpa [h] using (sum_avg_eq_avg_sum (f := h)).symm
            _ =
              ∑ i : Fin R, ∑ j : Fin R,
                p i * p j *
                  Probability.avg (fun x : LongCodePoint q R =>
                    ∑ y : LongCodePoint q R,
                      longCodeKernel (q := q) (R := R) ρ x y *
                        (if x i = y j then 1 else 0 : ℝ)) := by
                          refine Finset.sum_congr rfl ?_
                          intro i hi
                          calc
                            Probability.avg (fun x : LongCodePoint q R =>
                              ∑ y : LongCodePoint q R,
                                longCodeKernel (q := q) (R := R) ρ x y *
                                  ∑ j : Fin R, p i * p j * (if x i = y j then 1 else 0 : ℝ))
                                =
                              ∑ j : Fin R,
                                Probability.avg (fun x : LongCodePoint q R =>
                                  ∑ y : LongCodePoint q R,
                                    longCodeKernel (q := q) (R := R) ρ x y *
                                      (p i * p j * (if x i = y j then 1 else 0 : ℝ))) := by
                                        let h : Fin R → LongCodePoint q R → ℝ := fun j x =>
                                          ∑ y : LongCodePoint q R,
                                            longCodeKernel (q := q) (R := R) ρ x y *
                                              (p i * p j * (if x i = y j then 1 else 0 : ℝ))
                                        have hswap :
                                            ∀ x : LongCodePoint q R,
                                              (∑ j : Fin R, h j x)
                                                =
                                              ∑ y : LongCodePoint q R,
                                                longCodeKernel (q := q) (R := R) ρ x y *
                                                  ∑ j : Fin R,
                                                    p i * p j * (if x i = y j then 1 else 0 : ℝ) := by
                                          intro x
                                          calc
                                            ∑ j : Fin R, h j x
                                                =
                                              ∑ j : Fin R,
                                                ∑ y : LongCodePoint q R,
                                                  longCodeKernel (q := q) (R := R) ρ x y *
                                                    (p i * p j * (if x i = y j then 1 else 0 : ℝ)) := by
                                                      rfl
                                            _ =
                                              ∑ y : LongCodePoint q R,
                                                ∑ j : Fin R,
                                                  longCodeKernel (q := q) (R := R) ρ x y *
                                                    (p i * p j * (if x i = y j then 1 else 0 : ℝ)) := by
                                                      rw [Finset.sum_comm]
                                            _ =
                                              ∑ y : LongCodePoint q R,
                                                longCodeKernel (q := q) (R := R) ρ x y *
                                                  ∑ j : Fin R,
                                                    p i * p j * (if x i = y j then 1 else 0 : ℝ) := by
                                                      refine Finset.sum_congr rfl ?_
                                                      intro y hy
                                                      rw [← Finset.mul_sum]
                                        calc
                                          Probability.avg (fun x : LongCodePoint q R =>
                                            ∑ y : LongCodePoint q R,
                                              longCodeKernel (q := q) (R := R) ρ x y *
                                                ∑ j : Fin R, p i * p j * (if x i = y j then 1 else 0 : ℝ))
                                              =
                                            Probability.avg (fun x : LongCodePoint q R => ∑ j : Fin R, h j x) := by
                                                apply avg_congr
                                                intro x
                                                symm
                                                exact hswap x
                                          _ = ∑ j : Fin R, Probability.avg (h j) := by
                                                simpa [h] using (sum_avg_eq_avg_sum (f := h)).symm
                            _ =
                              ∑ j : Fin R,
                                p i * p j *
                                  Probability.avg (fun x : LongCodePoint q R =>
                                    ∑ y : LongCodePoint q R,
                                      longCodeKernel (q := q) (R := R) ρ x y *
                                        (if x i = y j then 1 else 0 : ℝ)) := by
                                          refine Finset.sum_congr rfl ?_
                                          intro j hj
                                          calc
                                            Probability.avg (fun x : LongCodePoint q R =>
                                              ∑ y : LongCodePoint q R,
                                                longCodeKernel (q := q) (R := R) ρ x y *
                                                  (p i * p j * (if x i = y j then 1 else 0 : ℝ)))
                                                =
                                              Probability.avg (fun x : LongCodePoint q R =>
                                                p i * p j *
                                                  ∑ y : LongCodePoint q R,
                                                    longCodeKernel (q := q) (R := R) ρ x y *
                                                      (if x i = y j then 1 else 0 : ℝ)) := by
                                                        apply avg_congr
                                                        intro x
                                                        calc
                                                          ∑ y : LongCodePoint q R,
                                                              longCodeKernel (q := q) (R := R) ρ x y *
                                                                (p i * p j * (if x i = y j then 1 else 0 : ℝ))
                                                              =
                                                            ∑ y : LongCodePoint q R,
                                                              p i * p j *
                                                                (longCodeKernel (q := q) (R := R) ρ x y *
                                                                  (if x i = y j then 1 else 0 : ℝ)) := by
                                                                    refine Finset.sum_congr rfl ?_
                                                                    intro y hy
                                                                    ring
                                                          _ =
                                                            p i * p j *
                                                              ∑ y : LongCodePoint q R,
                                                                longCodeKernel (q := q) (R := R) ρ x y *
                                                                  (if x i = y j then 1 else 0 : ℝ) := by
                                                                    rw [Finset.mul_sum]
                                            _ = p i * p j *
                                                  Probability.avg (fun x : LongCodePoint q R =>
                                                    ∑ y : LongCodePoint q R,
                                                      longCodeKernel (q := q) (R := R) ρ x y *
                                                        (if x i = y j then 1 else 0 : ℝ)) := by
                                                    unfold Probability.avg
                                                    have hcard_ne :
                                                        (Fintype.card (LongCodePoint q R) : ℝ) ≠ 0 := by
                                                      exact_mod_cast Fintype.card_ne_zero
                                                    rw [← Finset.mul_sum]
                                                    field_simp [hcard_ne]
            _ =
              ∑ i : Fin R, ∑ j : Fin R, p i * p j *
                longCodeCoordPairAcceptance (q := q) (R := R) ρ i j := by
                  refine Finset.sum_congr rfl ?_
                  intro i hi
                  refine Finset.sum_congr rfl ?_
                  intro j hj
                  rfl
    _ =
      ∑ i : Fin R, p i * p i * (ρ + (1 - ρ) / q) +
        ∑ i : Fin R, ∑ j : Fin R, if i = j then 0 else p i * p j * (1 / q) := by
          calc
            ∑ i : Fin R, ∑ j : Fin R, p i * p j *
              longCodeCoordPairAcceptance (q := q) (R := R) ρ i j
                =
              ∑ i : Fin R, ∑ j : Fin R,
                if i = j then p i * p j * (ρ + (1 - ρ) / q)
                else p i * p j * (1 / q) := by
                  refine Finset.sum_congr rfl ?_
                  intro i hi
                  refine Finset.sum_congr rfl ?_
                  intro j hj
                  by_cases hij : i = j
                  · subst hij
                    simp [longCodeCoordPairAcceptance_same]
                  · simp [hij, longCodeCoordPairAcceptance_distinct (q := q) (R := R) ρ hij]
            _ =
              ∑ i : Fin R, p i * p i * (ρ + (1 - ρ) / q) +
                ∑ i : Fin R, ∑ j : Fin R, if i = j then 0 else p i * p j * (1 / q) := by
                  have hsplit :
                      ∀ i : Fin R,
                        (∑ j : Fin R,
                          (if i = j then p i * p j * (ρ + (1 - ρ) / q)
                          else p i * p j * (1 / q)))
                          =
                        p i * p i * (ρ + (1 - ρ) / q) +
                          (∑ j : Fin R, (if i = j then (0 : ℝ) else p i * p j * (1 / q))) := by
                            intro i
                            calc
                              (∑ j : Fin R,
                                  (if i = j then p i * p j * (ρ + (1 - ρ) / q)
                                  else p i * p j * (1 / q)))
                                  =
                              (∑ j : Fin R,
                                  ((if i = j then p i * p i * (ρ + (1 - ρ) / q) else (0 : ℝ)) +
                                    (if i = j then (0 : ℝ) else p i * p j * (1 / q)))) := by
                                      refine Finset.sum_congr rfl ?_
                                      intro j hj
                                      by_cases hij : i = j <;> simp [hij]
                              _ =
                                (∑ j : Fin R, (if i = j then p i * p i * (ρ + (1 - ρ) / q) else (0 : ℝ))) +
                                  (∑ j : Fin R, (if i = j then (0 : ℝ) else p i * p j * (1 / q))) := by
                                      rw [Finset.sum_add_distrib]
                              _ =
                                p i * p i * (ρ + (1 - ρ) / q) +
                                  (∑ j : Fin R, (if i = j then (0 : ℝ) else p i * p j * (1 / q))) := by
                                      simp
                  calc
                    ∑ i : Fin R, ∑ j : Fin R,
                        (if i = j then p i * p j * (ρ + (1 - ρ) / q)
                        else p i * p j * (1 / q))
                        =
                      ∑ i : Fin R,
                        (p i * p i * (ρ + (1 - ρ) / q) +
                          (∑ j : Fin R, (if i = j then (0 : ℝ) else p i * p j * (1 / q)))) := by
                            refine Finset.sum_congr rfl ?_
                            intro i hi
                            exact hsplit i
                    _ =
                      ∑ i : Fin R, p i * p i * (ρ + (1 - ρ) / q) +
                        ∑ i : Fin R, ∑ j : Fin R, (if i = j then (0 : ℝ) else p i * p j * (1 / q)) := by
                            rw [Finset.sum_add_distrib]
    _ =
      (ρ + (1 - ρ) / q) * ∑ i : Fin R, (p i)^2 +
        (1 / q) * ((∑ i : Fin R, p i)^2 - ∑ i : Fin R, (p i)^2) := by
          congr 1
          · calc
              ∑ i : Fin R, p i * p i * (ρ + (1 - ρ) / q)
                  = ∑ i : Fin R, (p i)^2 * (ρ + (1 - ρ) / q) := by
                      refine Finset.sum_congr rfl ?_
                      intro i hi
                      simp [pow_two, mul_assoc]
              _ = (∑ i : Fin R, (p i)^2) * (ρ + (1 - ρ) / q) := by
                      rw [Finset.sum_mul]
              _ = (ρ + (1 - ρ) / q) * ∑ i : Fin R, (p i)^2 := by
                      ring
          · calc
              ∑ i : Fin R, ∑ j : Fin R, (if i = j then (0 : ℝ) else p i * p j * (1 / (q : ℝ)))
                  =
                (1 / (q : ℝ)) * ∑ i : Fin R, ∑ j : Fin R, (if i = j then (0 : ℝ) else p i * p j) := by
                    calc
                      ∑ i : Fin R, ∑ j : Fin R, (if i = j then (0 : ℝ) else p i * p j * (1 / (q : ℝ)))
                          =
                        ∑ i : Fin R, ∑ j : Fin R, ((if i = j then (0 : ℝ) else p i * p j) * (1 / (q : ℝ))) := by
                            refine Finset.sum_congr rfl ?_
                            intro i hi
                            refine Finset.sum_congr rfl ?_
                            intro j hj
                            by_cases hij : i = j <;> simp [hij]
                      _ =
                        (∑ i : Fin R, ∑ j : Fin R, (if i = j then (0 : ℝ) else p i * p j)) * (1 / (q : ℝ)) := by
                            rw [Finset.sum_mul]
                            simp_rw [Finset.sum_mul]
                      _ =
                        (1 / (q : ℝ)) * ∑ i : Fin R, ∑ j : Fin R, (if i = j then (0 : ℝ) else p i * p j) := by
                            ring
              _ =
                (1 / (q : ℝ)) * ((∑ i : Fin R, p i)^2 - ∑ i : Fin R, (p i)^2) := by
                    rw [sum_offDiag_eq_sq_sub_sum_sq]
    _ = (1 / q) + ρ * (1 - 1 / q) * ∑ i : Fin R, (p i)^2 := by
          have hp_sq : (∑ i : Fin R, p i)^2 = 1 := by
            rw [hp_sum]
            ring
          rw [hp_sq]
          let s : ℝ := ∑ i : Fin R, (p i)^2
          change (ρ + (1 - ρ) / q) * s + (1 / q) * (1 - s) =
            (1 / q) + ρ * (1 - 1 / q) * s
          ring

/-- The honest proof family is accepted with probability
`avg_u (1/q + ρ (1 - 1/q) ∑_i p_{u,i}²)`. -/
theorem longCodeVerifierAcceptance_honest_eq
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D) [Nonempty G.U]
    (ρ : ℝ) (labV : G.V → Fin R) :
    longCodeVerifierAcceptance (q := q) G ρ (longCodeHonestFamily (q := q) G labV)
      =
    Probability.avg (fun u : G.U =>
      (1 / q) + ρ * (1 - 1 / q) *
        ∑ i : Fin R, (longCodeNeighborProfile (q := q) G labV u i)^2) := by
  rw [longCodeVerifierAcceptance_eq_cloud]
  apply avg_congr
  intro u
  simpa [longCodeProfileAcceptance, longCodeCloudFiber_honest_eq_profileFiber] using
    longCodeProfileAcceptance_eq (q := q) (R := R) (ρ := ρ)
      (p := longCodeNeighborProfile (q := q) G labV u)
      (sum_longCodeNeighborProfile_eq_one (q := q) G labV u)

theorem longCodeVerifierAcceptance_honest_eq_avg_localSatProb_sq
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D) [Nonempty G.U]
    (ρ : ℝ) (labV : G.V → Fin R) :
    longCodeVerifierAcceptance (q := q) G ρ (longCodeHonestFamily (q := q) G labV)
      =
    (1 / q) + ρ * (1 - 1 / q) *
      Probability.avg (fun u : G.U => ∑ i : Fin R, (longCodeNeighborProfile (q := q) G labV u i)^2) := by
  rw [longCodeVerifierAcceptance_honest_eq (q := q) (G := G) (ρ := ρ) (labV := labV)]
  let s : G.U → ℝ := fun u =>
    ∑ i : Fin R, (longCodeNeighborProfile (q := q) G labV u i)^2
  calc
    Probability.avg (fun u : G.U => (1 / q) + ρ * (1 - 1 / q) * s u)
        = Probability.avg (fun _ : G.U => (1 / q : ℝ)) + Probability.avg (fun u : G.U => ρ * (1 - 1 / q) * s u) := by
            unfold Probability.avg
            rw [Finset.sum_add_distrib]
            ring
    _ = (1 / q : ℝ) + Probability.avg (fun u : G.U => ρ * (1 - 1 / q) * s u) := by
          simp [Probability.avg]
    _ = (1 / q : ℝ) + ρ * (1 - 1 / q) * Probability.avg s := by
          unfold Probability.avg
          congr 1
          have hsum :
              ∑ u : G.U, ρ * (1 - 1 / q) * s u
                =
              (ρ * (1 - 1 / q)) * ∑ u : G.U, s u := by
            simpa using
              (Finset.mul_sum (s := Finset.univ) (f := s) (a := ρ * (1 - 1 / q))).symm
          rw [hsum]
          ring
    _ = (1 / q : ℝ) + ρ * (1 - 1 / q) *
          Probability.avg (fun u : G.U => ∑ i : Fin R, (longCodeNeighborProfile (q := q) G labV u i)^2) := by
          rfl

/-- The square of the local satisfaction probability at `u` is at most `∑_i p_{u,i}²`. -/
theorem longCodeLocalSatProb_sq_le_profileSqSum
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (labU : G.U → Fin R) (labV : G.V → Fin R) (u : G.U) :
    (longCodeLocalSatProb (q := q) G labU labV u)^2
      ≤
    ∑ i : Fin R, (longCodeNeighborProfile (q := q) G labV u i)^2 := by
  unfold longCodeLocalSatProb
  let f : Fin R → ℝ := fun i => (longCodeNeighborProfile (q := q) G labV u i)^2
  have hnonneg :
      0 ≤
        ∑ i : Fin R, f i - f (labU u) := by
    have hsplit :
        f (labU u) + Finset.sum (Finset.univ.erase (labU u)) f = ∑ i : Fin R, f i := by
      exact
        Finset.add_sum_erase (s := Finset.univ)
          (f := f)
          (Finset.mem_univ (labU u))
    have hsum_nonneg :
        0 ≤ Finset.sum (Finset.univ.erase (labU u)) f := by
      refine Finset.sum_nonneg ?_
      intro i hi
      positivity
    have hdiff :
        ∑ i : Fin R, f i - f (labU u)
          =
        Finset.sum (Finset.univ.erase (labU u)) f := by
      linarith [hsplit]
    rw [hdiff]
    exact hsum_nonneg
  have hle : f (labU u) ≤ ∑ i : Fin R, f i := by
    linarith
  simpa [f] using hle

/-- Completeness: if the local satisfaction probability of the labelings `labU`, `labV` has average
at least `1 - η` over the left vertices (with `η ≤ 1`, `0 ≤ ρ`), the honest proof family is
accepted with probability at least `1/q + ρ (1 - 1/q) (1 - η)²`. -/
theorem longCodeVerifierAcceptance_honest_ge_of_localSatProb_avg_ge
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D) [Nonempty G.U]
    (ρ η : ℝ) (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hη : η ≤ 1)
    (hρ : 0 ≤ ρ)
    (havg : 1 - η ≤ Probability.avg (longCodeLocalSatProb (q := q) G labU labV)) :
    (1 / q) + ρ * (1 - 1 / q) * (1 - η)^2
      ≤ longCodeVerifierAcceptance (q := q) G ρ (longCodeHonestFamily (q := q) G labV) := by
  rw [longCodeVerifierAcceptance_honest_eq_avg_localSatProb_sq
    (q := q) (G := G) (ρ := ρ) (labV := labV)]
  have hpoint :
      Probability.avg (fun u : G.U => (longCodeLocalSatProb (q := q) G labU labV u)^2)
        ≤
      Probability.avg (fun u : G.U =>
        ∑ i : Fin R, (longCodeNeighborProfile (q := q) G labV u i)^2) := by
    unfold Probability.avg
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Finset.sum_le_sum ?_
    intro u hu
    exact longCodeLocalSatProb_sq_le_profileSqSum (q := q) (G := G) (labU := labU) (labV := labV) u
  have hjensen :
      (Probability.avg (longCodeLocalSatProb (q := q) G labU labV))^2
        ≤
      Probability.avg (fun u : G.U => (longCodeLocalSatProb (q := q) G labU labV u)^2) :=
    avg_sq_ge_sq_avg (f := longCodeLocalSatProb (q := q) G labU labV)
  have hsq : (1 - η)^2 ≤ (Probability.avg (longCodeLocalSatProb (q := q) G labU labV))^2 := by
    have hnonneg : 0 ≤ 1 - η := sub_nonneg.mpr hη
    have hnonneg_avg : 0 ≤ Probability.avg (longCodeLocalSatProb (q := q) G labU labV) := le_trans hnonneg havg
    nlinarith
  have hmain :
      (1 - η)^2
        ≤
      Probability.avg (fun u : G.U =>
        ∑ i : Fin R, (longCodeNeighborProfile (q := q) G labV u i)^2) := by
    exact le_trans hsq (le_trans hjensen hpoint)
  have hq_ge_one : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.succ_le_of_lt (NeZero.pos q)
  have hfactor : 0 ≤ 1 - 1 / (q : ℝ) := by
    have hq_inv_le : (1 / (q : ℝ)) ≤ 1 := by
      simpa using (one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hq_ge_one)
    linarith
  have hcoeff : 0 ≤ ρ * (1 - 1 / (q : ℝ)) := mul_nonneg hρ hfactor
  nlinarith

end

end
end UniqueGames
