import UniqueGames.LongCode.FourierExpansion
import UniqueGames.InfluenceList.Projection.LabelCoverSampler

/-!
# Projection Fourier pushforward for q-ary long codes

For a projection `π : Fin RL → Fin RR`, a left
Fourier frequency `β` pushes forward to the right frequency obtained by summing
`β` over each projection fiber.  The projection sampler then correlates
`χ_β(X)` only with the matching right character `χ_{π_*β}(Y)`, with multiplier
`ρ ^ |supp β|`.

The same file records the folded-fiber support consequence: pure projection-kernel Fourier
modes vanish fiberwise for folded q-ary tables.  The Boolean example at the bottom of the
file shows that exact containment of low native degree in low pushed-forward degree fails.
-/

namespace UniqueGames
section
open Boolean

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- The fiber of a projection edge over a right coordinate. -/
abbrev ProjectionPushFiber {RL RR : ℕ} (π : Fin RL → Fin RR) (j : Fin RR) :=
  {i : Fin RL // π i = j}

/-- The canonical equivalence between the sigma type of projection fibers and left coordinates. -/
def projectionPushFiberSigmaEquiv {RL RR : ℕ} (π : Fin RL → Fin RR) :
    (Σ j : Fin RR, ProjectionPushFiber π j) ≃ Fin RL where
  toFun s := s.2.1
  invFun i := ⟨π i, ⟨i, rfl⟩⟩
  left_inv s := by
    rcases s with ⟨j, i, hij⟩
    cases hij
    rfl
  right_inv i := rfl

@[simp]
theorem projectionPushFiberSigmaEquiv_apply
    {RL RR : ℕ} (π : Fin RL → Fin RR)
    (s : Σ j : Fin RR, ProjectionPushFiber π j) :
    projectionPushFiberSigmaEquiv π s = s.2.1 :=
  rfl

@[simp]
theorem projectionPushFiberSigmaEquiv_symm_apply
    {RL RR : ℕ} (π : Fin RL → Fin RR) (i : Fin RL) :
    (projectionPushFiberSigmaEquiv π).symm i = ⟨π i, ⟨i, rfl⟩⟩ :=
  rfl

/-- Fourier-frequency pushforward along a projection edge. -/
def longCodeProjectionPushforward
    {q RL RR : ℕ} [NeZero q] (π : Fin RL → Fin RR)
    (β : LongCodePoint q RL) : LongCodePoint q RR :=
  fun j => ∑ i : ProjectionPushFiber π j, β i.1

/-- Total Fourier charge of a q-ary long-code frequency. -/
def longCodeTotalCharge
    {q R : ℕ} [NeZero q] (β : LongCodePoint q R) : LongCodeValue q :=
  ∑ i : Fin R, β i

theorem longCodeProjectionPushforward_totalCharge
    {q RL RR : ℕ} [NeZero q] (π : Fin RL → Fin RR)
    (β : LongCodePoint q RL) :
    longCodeTotalCharge (q := q) (R := RR)
        (longCodeProjectionPushforward (q := q) π β)
      =
    longCodeTotalCharge (q := q) (R := RL) β := by
  classical
  unfold longCodeTotalCharge longCodeProjectionPushforward
  calc
    ∑ j : Fin RR, ∑ i : ProjectionPushFiber π j, β i.1
        =
      ∑ s : Σ j : Fin RR, ProjectionPushFiber π j, β s.2.1 := by
        exact (Fintype.sum_sigma (fun s : Σ j : Fin RR, ProjectionPushFiber π j => β s.2.1)).symm
    _ = ∑ i : Fin RL, β i := by
        exact
          Fintype.sum_equiv
            (projectionPushFiberSigmaEquiv π)
            (fun s : Σ j : Fin RR, ProjectionPushFiber π j => β s.2.1)
            (fun i : Fin RL => β i)
            (by intro s; rfl)

theorem longCodeProjectionPushforward_weighted_sum
    {q RL RR : ℕ} [NeZero q] (π : Fin RL → Fin RR)
    (β : LongCodePoint q RL) (y : LongCodePoint q RR) :
    (∑ j : Fin RR, longCodeProjectionPushforward (q := q) π β j * y j)
      =
    ∑ i : Fin RL, β i * y (π i) := by
  classical
  unfold longCodeProjectionPushforward
  calc
    ∑ j : Fin RR, (∑ i : ProjectionPushFiber π j, β i.1) * y j
        =
      ∑ j : Fin RR, ∑ i : ProjectionPushFiber π j, β i.1 * y j := by
        simp [Finset.sum_mul]
    _ =
      ∑ s : Σ j : Fin RR, ProjectionPushFiber π j, β s.2.1 * y s.1 := by
        exact
          (Fintype.sum_sigma
            (fun s : Σ j : Fin RR, ProjectionPushFiber π j => β s.2.1 * y s.1)).symm
    _ = ∑ i : Fin RL, β i * y (π i) := by
        exact
          Fintype.sum_equiv
            (projectionPushFiberSigmaEquiv π)
            (fun s : Σ j : Fin RR, ProjectionPushFiber π j => β s.2.1 * y s.1)
            (fun i : Fin RL => β i * y (π i))
            (by
              intro s
              rcases s with ⟨j, i, hij⟩
              cases hij
              rfl)

/-- Characters of a projected left center are right characters at the pushed-forward frequency. -/
theorem longCodeChar_projectionCenterLR
    {q RL RR : ℕ} [NeZero q] (π : Fin RL → Fin RR)
    (β : LongCodePoint q RL) (y : LongCodePoint q RR) :
    longCodeChar (q := q) (R := RL) β
        (longCodeProjectionCenterLR (q := q) (RL := RL) (RR := RR) π y)
      =
    longCodeChar (q := q) (R := RR)
      (longCodeProjectionPushforward (q := q) π β) y := by
  rw [longCodeChar_eq_stdAddChar_sum, longCodeChar_eq_stdAddChar_sum]
  congr 1
  exact (longCodeProjectionPushforward_weighted_sum (q := q) π β y).symm

/-- Complex projection-noise operator from left to right q-ary cubes. -/
def longCodeProjectionNoiseC
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    (h : LongCodeComplexFunc q RL) : LongCodeComplexFunc q RR :=
  fun y => ∑ x : LongCodePoint q RL,
    (longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y : ℂ) * h x

/-- Projection noise sends a left character to the pushed-forward right character. -/
theorem longCodeProjectionNoiseC_char_eq
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    (β : LongCodePoint q RL) (y : LongCodePoint q RR) :
    longCodeProjectionNoiseC (q := q) (RL := RL) (RR := RR) ρ π
        (longCodeChar (q := q) (R := RL) β) y
      =
    ((ρ : ℂ) ^ longCodeDegree (q := q) β) *
      longCodeChar (q := q) (R := RR)
        (longCodeProjectionPushforward (q := q) π β) y := by
  unfold longCodeProjectionNoiseC
  change longCodeNoiseC (q := q) (R := RL) ρ
      (longCodeChar (q := q) (R := RL) β)
      (longCodeProjectionCenterLR (q := q) (RL := RL) (RR := RR) π y)
    =
    ((ρ : ℂ) ^ longCodeDegree (q := q) β) *
      longCodeChar (q := q) (R := RR)
        (longCodeProjectionPushforward (q := q) π β) y
  rw [longCodeNoiseC_char_eq]
  rw [longCodeChar_projectionCenterLR]

/--
Projection character correlation: under the projection sampler, `χ_β(X)` only
correlates with `χ_γ(Y)` when `γ = π_*β`.
-/
def projectionCharacterCorrelation
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    (β : LongCodePoint q RL) (γ : LongCodePoint q RR) : ℂ :=
  ((Fintype.card (LongCodePoint q RR) : ℂ)⁻¹) *
    ∑ y : LongCodePoint q RR,
      longCodeProjectionNoiseC (q := q) (RL := RL) (RR := RR) ρ π
          (longCodeChar (q := q) (R := RL) β) y *
        conj (longCodeChar (q := q) (R := RR) γ y)

/--
Exact projection-character correlation identity.

After projection noise from the right cube to the left cube, the left character
`χ_β(X)` has nonzero correlation with a right character `χ_γ(Y)` exactly when
`γ = π_*β`.  In the matching case the correlation is the native noise
multiplier `ρ ^ |supp β|`.
-/
theorem projectionCharacterCorrelation_eq_ite
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    (β : LongCodePoint q RL) (γ : LongCodePoint q RR) :
    projectionCharacterCorrelation (q := q) ρ π β γ
      =
    if γ = longCodeProjectionPushforward (q := q) π β then
      (ρ : ℂ) ^ longCodeDegree (q := q) β
    else
      0 := by
  let βpush : LongCodePoint q RR := longCodeProjectionPushforward (q := q) π β
  let c : ℂ := (ρ : ℂ) ^ longCodeDegree (q := q) β
  have horth :=
    avg_longCodeChar_mul_conj_eq_ite (q := q) (R := RR) βpush γ
  unfold projectionCharacterCorrelation
  calc
    ((Fintype.card (LongCodePoint q RR) : ℂ)⁻¹) *
        ∑ y : LongCodePoint q RR,
          longCodeProjectionNoiseC (q := q) (RL := RL) (RR := RR) ρ π
              (longCodeChar (q := q) (R := RL) β) y *
            conj (longCodeChar (q := q) (R := RR) γ y)
        =
      ((Fintype.card (LongCodePoint q RR) : ℂ)⁻¹) *
        ∑ y : LongCodePoint q RR,
          (c * longCodeChar (q := q) (R := RR) βpush y) *
            conj (longCodeChar (q := q) (R := RR) γ y) := by
          refine congrArg (((Fintype.card (LongCodePoint q RR) : ℂ)⁻¹) * ·) ?_
          refine Finset.sum_congr rfl ?_
          intro y _hy
          simp [βpush, c, longCodeProjectionNoiseC_char_eq]
    _ =
      c *
        (((Fintype.card (LongCodePoint q RR) : ℂ)⁻¹) *
          ∑ y : LongCodePoint q RR,
            longCodeChar (q := q) (R := RR) βpush y *
              conj (longCodeChar (q := q) (R := RR) γ y)) := by
          simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    _ = c * (if βpush = γ then 1 else 0) := by
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using congrArg (fun z => c * z) horth
    _ =
      if γ = longCodeProjectionPushforward (q := q) π β then
        (ρ : ℂ) ^ longCodeDegree (q := q) β
      else
        0 := by
          by_cases hγ : γ = longCodeProjectionPushforward (q := q) π β
          · simp [hγ, βpush, c]
          · have hpush : βpush ≠ γ := by
              intro h
              exact hγ h.symm
            simp [hγ, hpush, βpush, c]

theorem longCodeChar_constPoint
    {q R : ℕ} [NeZero q] (β : LongCodePoint q R) (c : LongCodeValue q) :
    longCodeChar (q := q) (R := R) β
        (longCodeConstPoint (q := q) (R := R) c)
      =
    ZMod.stdAddChar (N := q) (longCodeTotalCharge (q := q) β * c) := by
  rw [longCodeChar_eq_stdAddChar_sum]
  congr 1
  unfold longCodeTotalCharge longCodeConstPoint
  rw [Finset.sum_mul]

theorem longCodeChar_add_constPoint
    {q R : ℕ} [NeZero q] (β : LongCodePoint q R)
    (x : LongCodePoint q R) (c : LongCodeValue q) :
    longCodeChar (q := q) (R := R) β
        (x + longCodeConstPoint (q := q) (R := R) c)
      =
    longCodeChar (q := q) (R := R) β x *
      ZMod.stdAddChar (N := q) (longCodeTotalCharge (q := q) β * c) := by
  change
    (stdLinearAddCharPi (q := q) (ι := Fin R) β)
        (x + longCodeConstPoint (q := q) (R := R) c)
      =
    (stdLinearAddCharPi (q := q) (ι := Fin R) β) x *
      ZMod.stdAddChar (N := q) (longCodeTotalCharge (q := q) β * c)
  rw [AddChar.map_add_eq_mul]
  congr 1
  simpa [longCodeChar] using
    longCodeChar_constPoint (q := q) (R := R) β c

theorem longCodeChar_add_constPoint_of_totalCharge_zero
    {q R : ℕ} [NeZero q] {β : LongCodePoint q R}
    (hβ : longCodeTotalCharge (q := q) β = 0)
    (x : LongCodePoint q R) (c : LongCodeValue q) :
    longCodeChar (q := q) (R := R) β
        (x + longCodeConstPoint (q := q) (R := R) c)
      =
    longCodeChar (q := q) (R := R) β x := by
  rw [longCodeChar_add_constPoint]
  simp [hβ]

/-- The fiber indicator `x ↦ [F x = a]` of a `q`-ary table, as a complex function. -/
def longCodeFiberC
    {q R : ℕ} [NeZero q] (F : LongCodeFunc q R) (a : LongCodeValue q) :
    LongCodeComplexFunc q R :=
  fun x => (longCodeFiber F a x : ℂ)

theorem longCodeFourierCoeff_const_one
    {q R : ℕ} [NeZero q] (β : LongCodePoint q R) :
    longCodeFourierCoeff (q := q) (R := R)
        (fun _ : LongCodePoint q R => (1 : ℂ)) β
      =
    if β = 0 then 1 else 0 := by
  have horth :=
    avg_longCodeChar_mul_conj_eq_ite
      (q := q) (R := R) (0 : LongCodePoint q R) β
  calc
    longCodeFourierCoeff (q := q) (R := R)
        (fun _ : LongCodePoint q R => (1 : ℂ)) β
        =
      ((∑ x : LongCodePoint q R,
          longCodeChar (q := q) (R := R) (0 : LongCodePoint q R) x *
            conj (longCodeChar (q := q) (R := R) β x)) : ℂ) /
        (Fintype.card (LongCodePoint q R) : ℂ) := by
        simp [longCodeFourierCoeff, longCodeChar, div_eq_mul_inv, mul_comm]
    _ = if (0 : LongCodePoint q R) = β then 1 else 0 := horth
    _ = if β = 0 then 1 else 0 := by
        by_cases hβ : β = 0
        · simp [hβ]
        · simp [hβ, eq_comm]

theorem sum_longCodeFourierCoeff_fiberC
    {q R : ℕ} [NeZero q] (F : LongCodeFunc q R) (β : LongCodePoint q R) :
    (∑ a : LongCodeValue q,
      longCodeFourierCoeff (q := q) (R := R) (longCodeFiberC F a) β)
      =
    longCodeFourierCoeff (q := q) (R := R)
      (fun _ : LongCodePoint q R => (1 : ℂ)) β := by
  classical
  unfold longCodeFourierCoeff longCodeFiberC
  rw [← Finset.mul_sum]
  congr 1
  calc
    ∑ a : LongCodeValue q,
        ∑ x : LongCodePoint q R,
          ↑(longCodeFiber F a x) * conj (longCodeChar (q := q) (R := R) β x)
        =
      ∑ x : LongCodePoint q R,
        ∑ a : LongCodeValue q,
          ↑(longCodeFiber F a x) * conj (longCodeChar (q := q) (R := R) β x) := by
        rw [Finset.sum_comm]
    _ =
      ∑ x : LongCodePoint q R,
        (∑ a : LongCodeValue q, ↑(longCodeFiber F a x)) *
          conj (longCodeChar (q := q) (R := R) β x) := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [Finset.sum_mul]
    _ =
      ∑ x : LongCodePoint q R,
        (1 : ℂ) * conj (longCodeChar (q := q) (R := R) β x) := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        have hsum : (∑ a : LongCodeValue q, (longCodeFiber F a x : ℂ)) = 1 := by
          exact_mod_cast sum_longCodeFiber_eq_one (q := q) (R := R) F x
        rw [hsum]
    _ =
      ∑ x : LongCodePoint q R,
        (fun _ : LongCodePoint q R => (1 : ℂ)) x *
          conj (longCodeChar (q := q) (R := R) β x) := by
        simp

theorem longCodeFourierCoeff_fiberC_shift
    {q R : ℕ} [NeZero q] {F : LongCodeFunc q R}
    (hF : LongCodeFolded F) {β : LongCodePoint q R}
    (hβcharge : longCodeTotalCharge (q := q) β = 0)
    (a c : LongCodeValue q) :
    longCodeFourierCoeff (q := q) (R := R) (longCodeFiberC F a) β
      =
    longCodeFourierCoeff (q := q) (R := R) (longCodeFiberC F (a - c)) β := by
  classical
  let C : LongCodePoint q R := longCodeConstPoint (q := q) (R := R) c
  unfold longCodeFourierCoeff longCodeFiberC
  congr 1
  let term : LongCodePoint q R → ℂ :=
    fun x => (longCodeFiber F a x : ℂ) *
      conj (longCodeChar (q := q) (R := R) β x)
  have hshift :
      ∑ x : LongCodePoint q R, term x
        =
      ∑ x : LongCodePoint q R, term (x + C) := by
    exact
      (Fintype.sum_equiv
        (Equiv.addRight C)
        (fun x : LongCodePoint q R => term (x + C))
        term
        (by intro x; rfl)).symm
  rw [hshift]
  refine Finset.sum_congr rfl ?_
  intro x _hx
  have hfiber := longCodeFiber_shift (q := q) (R := R) hF a c x
  have hchar :
      longCodeChar (q := q) (R := R) β (x + C)
        =
      longCodeChar (q := q) (R := R) β x := by
    simpa [C] using
      longCodeChar_add_constPoint_of_totalCharge_zero
        (q := q) (R := R) hβcharge x c
  simp [term, C, hfiber, hchar]

/--
Folded fiber Fourier support: a nonconstant zero-total-charge Fourier mode has
zero coefficient in every fiber indicator of a folded q-ary table.
-/
theorem longCodeFourierCoeff_foldedFiberC_eq_zero_of_totalCharge_zero
    {q R : ℕ} [NeZero q] {F : LongCodeFunc q R}
    (hF : LongCodeFolded F) {β : LongCodePoint q R}
    (hβ_ne : β ≠ 0)
    (hβcharge : longCodeTotalCharge (q := q) β = 0)
    (a : LongCodeValue q) :
    longCodeFourierCoeff (q := q) (R := R) (longCodeFiberC F a) β = 0 := by
  classical
  let coeff : ℂ :=
    longCodeFourierCoeff (q := q) (R := R) (longCodeFiberC F a) β
  have hsame :
      ∀ b : LongCodeValue q,
        longCodeFourierCoeff (q := q) (R := R) (longCodeFiberC F b) β = coeff := by
    intro b
    have hshift :=
      longCodeFourierCoeff_fiberC_shift
        (q := q) (R := R) hF hβcharge b (b - a)
    have hb : b - (b - a) = a := by abel
    simpa [coeff, hb] using hshift
  have hsum :=
    sum_longCodeFourierCoeff_fiberC (q := q) (R := R) F β
  have hconst :
      longCodeFourierCoeff (q := q) (R := R)
          (fun _ : LongCodePoint q R => (1 : ℂ)) β = 0 := by
    simpa [hβ_ne] using
      longCodeFourierCoeff_const_one (q := q) (R := R) β
  have hsum_coeff :
      ∑ b : LongCodeValue q,
        longCodeFourierCoeff (q := q) (R := R) (longCodeFiberC F b) β
        =
      ∑ _b : LongCodeValue q, coeff := by
    refine Finset.sum_congr rfl ?_
    intro b _hb
    exact hsame b
  have hmul_zero :
      (Fintype.card (LongCodeValue q) : ℂ) * coeff = 0 := by
    calc
      (Fintype.card (LongCodeValue q) : ℂ) * coeff
          =
        ∑ _b : LongCodeValue q, coeff := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ =
        ∑ b : LongCodeValue q,
          longCodeFourierCoeff (q := q) (R := R) (longCodeFiberC F b) β := hsum_coeff.symm
      _ =
        longCodeFourierCoeff (q := q) (R := R)
          (fun _ : LongCodePoint q R => (1 : ℂ)) β := hsum
      _ = 0 := hconst
  have hcard_ne : (Fintype.card (LongCodeValue q) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (LongCodeValue q) ≠ 0)
  have hcoeff : coeff = 0 := by
    exact (mul_eq_zero.mp hmul_zero).resolve_left hcard_ne
  simpa [coeff] using hcoeff

/--
Pure projection-kernel modes vanish fiberwise for folded q-ary tables.

If `π_*β = 0`, then the total Fourier charge of `β` is zero, so foldedness
forces every nonconstant fiber coefficient at `β` to vanish.  This is stronger
than cancellation after summing over answers; the vanishing is per fiber.
-/
theorem longCodeFourierCoeff_foldedFiberC_eq_zero_of_projectionKernel
    {q RL RR : ℕ} [NeZero q] (π : Fin RL → Fin RR)
    {F : LongCodeFunc q RL} (hF : LongCodeFolded F)
    {β : LongCodePoint q RL}
    (hβ_ne : β ≠ 0)
    (hpush : longCodeProjectionPushforward (q := q) π β = 0)
    (a : LongCodeValue q) :
    longCodeFourierCoeff (q := q) (R := RL) (longCodeFiberC F a) β = 0 := by
  have hcharge : longCodeTotalCharge (q := q) β = 0 := by
    rw [← longCodeProjectionPushforward_totalCharge (q := q) π β, hpush]
    simp [longCodeTotalCharge]
  exact longCodeFourierCoeff_foldedFiberC_eq_zero_of_totalCharge_zero
    (q := q) (R := RL) hF hβ_ne hcharge a

namespace ProjectionRouteAObstruction

/-!
## A Boolean example on degrees

A concrete Boolean example: the pushed-forward frequency has degree one on the right while the
left frequency has degree three. So the degree of a frequency is not bounded by the maximal fiber
size (here `2`) times its pushed-forward degree; a correct degree bound needs a tail term for the
degree hidden in fibers whose charges cancel.
-/

/-- The projection `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 1` from three left coordinates to two right ones. -/
def pi : Fin 3 → Fin 2
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

/-- The Boolean frequency with all three left coordinates active. -/
def beta : LongCodePoint 2 3 :=
  fun _ => 1

/-- The pushforward of `beta` along `pi`: charge `1` on the right coordinate `0`, while the two
charges in the fiber over `1` cancel. -/
def gamma : LongCodePoint 2 2 :=
  fun j => if j = 0 then 1 else 0

theorem pushforward_beta_eq_gamma :
    longCodeProjectionPushforward (q := 2) pi beta = gamma := by
  native_decide

theorem degree_beta_eq_three :
    longCodeDegree (q := 2) beta = 3 := by
  native_decide

theorem degree_gamma_eq_one :
    longCodeDegree (q := 2) gamma = 1 := by
  native_decide

/-- The correlation of `χ_beta` with `χ_gamma` under the projection sampler is `ρ ^ 3`: it decays
with the left degree `3`, not with the right degree `1`. -/
theorem projectionCharacterCorrelation_obstruction
    (ρ : ℝ) :
    projectionCharacterCorrelation (q := 2) ρ pi beta gamma = (ρ : ℂ) ^ 3 := by
  rw [projectionCharacterCorrelation_eq_ite]
  simp [pushforward_beta_eq_gamma, degree_beta_eq_three]

end ProjectionRouteAObstruction

end

end
end UniqueGames
