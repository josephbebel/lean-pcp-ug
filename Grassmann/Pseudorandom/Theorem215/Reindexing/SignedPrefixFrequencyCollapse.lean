import Grassmann.Pseudorandom.Theorem215.TermOneD1.RowZeroLiveShift

/-!
# Signed prefix-frequency collapse

Fourier steps in the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), the bound on `Term₁` of equation (30), which
pairs `λ₁` on `M₁` (Lean row `0`, "row zero") with `λ₃` on `M₃` (Lean row `2`, "row two").
Summing Fourier coefficients against the
character of a fixed point `(a, restShift)` over the prefix frequencies gives the tail character
times the Fourier coefficient of the restriction `y ↦ H (a, y)`. The file proves this identity,
its form along an equality of ranks `s + m = n`, and the resulting collapse of the
M₁ prefix and static-tail sums at a fixed static assignment for `Term₁`. Here the prefix is the
`s`-block of the rank layout of Lemma 3.20, the static tail `Qt` its `t`-block (the static
coordinates private to `M₁`), and a role `(shared,left)` a pair of frequency blocks
`(W, Y, D)`, `(Q, N, P, T)` of (29); *static* and *live* refer to
the §7 split of the coordinates of basis (26) into *live* ones (the `K_s` variables on which
the factors are Fourier-expanded) and *static* ones (held fixed).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v


/--
Signed prefix-frequency collapse at a fixed prefix `a`:
`∑_pref Ĥ(pref, r) · χ_{(pref, r)}(a, t) = χ_r(t) · (H(a, ·))^(r)`.

The character splits across the prefix and tail blocks, and summing the prefix character against
the Fourier coefficients is Fourier restriction at `a`. This is the Fourier step of Lemma 7.2
that precedes the variable-batch Cauchy–Schwarz inequality.
-/
theorem sum_fourierCoeff_mul_hCharacter_append_eq_tailCharacter_mul_restrict
    {s m : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (H : HVertex (Fin (s + m)) V → ℝ)
    (a : HVertex (Fin s) V) (restShift restFreq : HVertex (Fin m) V) :
    (∑ pref : Fin s → V,
      fourierCoeff B H (Fin.append pref restFreq) *
        hCharacter B (Fin.append pref restFreq) (Fin.append a restShift)) =
      hCharacter B restFreq restShift *
        fourierCoeff B (fun y : HVertex (Fin m) V => H (Fin.append a y))
          restFreq := by
  classical
  have hchar : ∀ pref : Fin s → V,
      hCharacter B (Fin.append pref restFreq) (Fin.append a restShift) =
        hCharacter B pref a * hCharacter B restFreq restShift := by
    intro pref
    rw [hCharacter_append]
    simp
  simp_rw [hchar]
  rw [fourierCoeff_restrict_fixedStatic B hB H a restFreq]
  calc
    (∑ pref : Fin s → V,
        fourierCoeff B H (Fin.append pref restFreq) *
          (hCharacter B pref a * hCharacter B restFreq restShift)) =
        (∑ pref : Fin s → V,
          fourierCoeff B H (Fin.append pref restFreq) * hCharacter B pref a) *
            hCharacter B restFreq restShift := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro pref _
          ring
    _ = hCharacter B restFreq restShift *
        ∑ pref : Fin s → V,
          fourierCoeff B H (Fin.append pref restFreq) * hCharacter B pref a := by
          rw [mul_comm]

/-- The character `hCharacter` is unchanged when both the frequency and the point are transported
along the same equality of ranks `m = n`. -/
theorem hCharacter_finTupleCast_pair
    {m n : ℕ} {V : Type v} [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (h : m = n)
    (freq value : HVertex (Fin m) V) :
    hCharacter B (finTupleCast h freq) (finTupleCast h value) =
      hCharacter B freq value := by
  subst n
  simp

/--
Rank-cast form of the signed prefix-frequency collapse, for a level table on `Fin n` whose
prefix/tail decomposition lives on `Fin (s + m)` with `s + m = n`. This is the form used for the
Term₁ rank layout.
-/
theorem sum_fourierCoeff_finTupleCast_mul_hCharacter_eq_tailCharacter_mul_restrict
    {s m n : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (h : s + m = n)
    (H : HVertex (Fin n) V → ℝ)
    (a : HVertex (Fin s) V) (restShift restFreq : HVertex (Fin m) V) :
    (∑ pref : Fin s → V,
      fourierCoeff B H (finTupleCast h (Fin.append pref restFreq)) *
        hCharacter B (finTupleCast h (Fin.append pref restFreq))
          (finTupleCast h (Fin.append a restShift))) =
      hCharacter B restFreq restShift *
        fourierCoeff B
          (fun y : HVertex (Fin m) V =>
            H (finTupleCast h (Fin.append a y))) restFreq := by
  have hcollapse :=
    sum_fourierCoeff_mul_hCharacter_append_eq_tailCharacter_mul_restrict
      B hB (recastTupleFunction h H) a restShift restFreq
  simp only [fourierCoeff_recastTupleFunction] at hcollapse
  simpa only [hCharacter_finTupleCast_pair B h, recastTupleFunction] using hcollapse

open Boolean
/--
Signed M₁ prefix sum at a fixed static assignment. The source layout of a static form-(18)
assignment gives a prefix and a tail translation; the signed sum over the M₁ compression
frequencies equals the tail character times the Fourier coefficient of the level table
restricted at that prefix.
-/
theorem termOneD1_sum_prefCoeff_mul_staticCharacter_eq_restrict
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (Qt : HVertex
      (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar)) V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) :
    let shift := termOneD1StaticSourceLayout data static
    let restFreq := Fin.append Qt
      (Fin.append (termOneSharedTail shared) (termOneLeftTail left))
    let restShift := Fin.append shift.1.2
      (Fin.append (termOneSharedTail shift.2.1) (termOneLeftTail shift.2.2))
    (∑ pref : Fin (termOneD1PrefixLength data) → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx)
          (termOneD1LayoutFrequency data ((pref, Qt), (shared, left))) *
        hCharacter B
          (termOneD1LayoutFrequency data ((pref, Qt), (shared, left)))
          (termOneD1LayoutFrequency data shift)) =
      hCharacter B restFreq restShift *
        fourierCoeff B
          (fun y => theorem213ZoomLevelTable F idx
            (finTupleCast (termOnePrefixRankLayout_data data)
              (Fin.append shift.1.1 y))) restFreq := by
  dsimp only
  exact
    sum_fourierCoeff_finTupleCast_mul_hCharacter_eq_tailCharacter_mul_restrict
      B hB (termOnePrefixRankLayout_data data)
      (theorem213ZoomLevelTable F idx)
      (termOneD1StaticSourceLayout data static).1.1
      (Fin.append (termOneD1StaticSourceLayout data static).1.2
        (Fin.append
          (termOneSharedTail (termOneD1StaticSourceLayout data static).2.1)
          (termOneLeftTail (termOneD1StaticSourceLayout data static).2.2)))
      (Fin.append Qt
        (Fin.append (termOneSharedTail shared) (termOneLeftTail left)))

open Boolean
/--
The fixed-static M₁ prefix collapse in Lemma 7.2.

Summing over both the compression-prefix and the static-tail frequencies restricts the level
table at the values `(a,Qt)` given by the static source layout. What remains is the
`(shared,left)` role character times a prefix Fourier coefficient over the role tail.
-/
theorem termOneD1_sum_Qt_prefCoeff_mul_staticCharacter_eq_prefixFourierCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) :
    let shift := termOneD1StaticSourceLayout data static
    let roleFreq := Fin.append (termOneSharedTail shared) (termOneLeftTail left)
    let roleShift := Fin.append (termOneSharedTail shift.2.1)
      (termOneLeftTail shift.2.2)
    (∑ Qt : HVertex
          (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar)) V,
      ∑ pref : Fin (termOneD1PrefixLength data) → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx)
            (termOneD1LayoutFrequency data ((pref, Qt), (shared, left))) *
          hCharacter B
            (termOneD1LayoutFrequency data ((pref, Qt), (shared, left)))
            (termOneD1LayoutFrequency data shift)) =
      hCharacter B roleFreq roleShift *
        prefixFourierCoefficientFunction B
          (fun y => theorem213ZoomLevelTable F idx
            (finTupleCast (termOnePrefixRankLayout_data data)
              (Fin.append shift.1.1 y))) roleFreq shift.1.2 := by
  dsimp only
  have hcollapse :=
    sum_fourierCoeff_mul_hCharacter_append_eq_tailCharacter_mul_restrict
      B hB
      (fun y => theorem213ZoomLevelTable F idx
        (finTupleCast (termOnePrefixRankLayout_data data)
          (Fin.append (termOneD1StaticSourceLayout data static).1.1 y)))
      (termOneD1StaticSourceLayout data static).1.2
      (Fin.append
        (termOneSharedTail (termOneD1StaticSourceLayout data static).2.1)
        (termOneLeftTail (termOneD1StaticSourceLayout data static).2.2))
      (Fin.append (termOneSharedTail shared) (termOneLeftTail left))
  calc
    (∑ Qt,
      ∑ pref,
        fourierCoeff B (theorem213ZoomLevelTable F idx)
            (termOneD1LayoutFrequency data ((pref, Qt), (shared, left))) *
          hCharacter B
            (termOneD1LayoutFrequency data ((pref, Qt), (shared, left)))
            (termOneD1LayoutFrequency data
              (termOneD1StaticSourceLayout data static))) =
        ∑ Qt,
          fourierCoeff B
              (fun y => theorem213ZoomLevelTable F idx
                (finTupleCast (termOnePrefixRankLayout_data data)
                  (Fin.append (termOneD1StaticSourceLayout data static).1.1 y)))
              (Fin.append Qt
                (Fin.append (termOneSharedTail shared) (termOneLeftTail left))) *
            hCharacter B
              (Fin.append Qt
                (Fin.append (termOneSharedTail shared) (termOneLeftTail left)))
              (Fin.append (termOneD1StaticSourceLayout data static).1.2
                (Fin.append
                  (termOneSharedTail (termOneD1StaticSourceLayout data static).2.1)
                  (termOneLeftTail
                    (termOneD1StaticSourceLayout data static).2.2))) := by
          apply Finset.sum_congr rfl
          intro Qt _
          rw [termOneD1_sum_prefCoeff_mul_staticCharacter_eq_restrict
            data B hB F static Qt shared left]
          rw [mul_comm]
    _ = hCharacter B
          (Fin.append (termOneSharedTail shared) (termOneLeftTail left))
          (Fin.append
            (termOneSharedTail (termOneD1StaticSourceLayout data static).2.1)
            (termOneLeftTail (termOneD1StaticSourceLayout data static).2.2)) *
        prefixFourierCoefficientFunction B
          (fun y => theorem213ZoomLevelTable F idx
            (finTupleCast (termOnePrefixRankLayout_data data)
              (Fin.append (termOneD1StaticSourceLayout data static).1.1 y)))
          (Fin.append (termOneSharedTail shared) (termOneLeftTail left))
          (termOneD1StaticSourceLayout data static).1.2 := by
            exact hcollapse

open Boolean
/-- The role sum `∑_{shared,left} c(shared,left) · g(shared,left)`, where `c` is the prefix
Fourier coefficient over the `(shared,left)` role tail of the level table restricted at the
prefix given by the static source layout. It is what remains of the fixed-static signed sum after
the M₁ prefix and static-tail Fourier inversion. -/
noncomputable def termOneD1RolePrefixFourierSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (g :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right →
        Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
          data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6 → ℝ) : ℝ :=
  ∑ shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right,
    ∑ left :
        Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
          data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
      prefixFourierCoefficientFunction B
          (fun y => theorem213ZoomLevelTable F idx
            (finTupleCast (termOnePrefixRankLayout_data data)
              (Fin.append (termOneD1StaticSourceLayout data static).1.1 y)))
          (Fin.append (termOneSharedTail shared) (termOneLeftTail left))
          (termOneD1StaticSourceLayout data static).1.2 * g shared left

open Boolean
/--
Summed form of the fixed-static M₁ prefix collapse: for any weight `g` depending only on
`(shared,left)`, the sum over `Qt`, the roles and the prefix frequencies of the signed
coefficients times `g` equals `termOneD1RolePrefixFourierSum`. This is the inner signed sum that
appears after the K₃ target/complement reindexing of M₃ in Lemma 7.2.
-/
theorem termOneD1_fixedStaticSignedSum_eq_rolePrefixFourierSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (g :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right →
        Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
          data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6 → ℝ) :
    let shift := termOneD1StaticSourceLayout data static
    (∑ Qt : HVertex
          (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar)) V,
      ∑ shared :
          Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right,
        ∑ left :
            Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
              data.HN.carriers.delta1 data.HN.carriers.phi5
              data.HN.carriers.phi6,
          (∑ pref : Fin (termOneD1PrefixLength data) → V,
            fourierCoeff B (theorem213ZoomLevelTable F idx)
                (termOneD1LayoutFrequency data ((pref, Qt), (shared, left))) *
              hCharacter B
                (termOneD1LayoutFrequency data ((pref, Qt), (shared, left)))
                (termOneD1LayoutFrequency data shift)) * g shared left) =
      termOneD1RolePrefixFourierSum data B F static g := by
  dsimp only
  unfold termOneD1RolePrefixFourierSum
  calc
    (∑ Qt, ∑ shared, ∑ left,
        (∑ pref,
          fourierCoeff B (theorem213ZoomLevelTable F idx)
              (termOneD1LayoutFrequency data ((pref, Qt), (shared, left))) *
            hCharacter B
              (termOneD1LayoutFrequency data ((pref, Qt), (shared, left)))
              (termOneD1LayoutFrequency data
                (termOneD1StaticSourceLayout data static))) * g shared left) =
      ∑ shared, ∑ Qt, ∑ left,
        (∑ pref,
          fourierCoeff B (theorem213ZoomLevelTable F idx)
              (termOneD1LayoutFrequency data ((pref, Qt), (shared, left))) *
            hCharacter B
              (termOneD1LayoutFrequency data ((pref, Qt), (shared, left)))
              (termOneD1LayoutFrequency data
                (termOneD1StaticSourceLayout data static))) * g shared left := by
          rw [Finset.sum_comm]
    _ = ∑ shared, ∑ left, ∑ Qt,
        (∑ pref,
          fourierCoeff B (theorem213ZoomLevelTable F idx)
              (termOneD1LayoutFrequency data ((pref, Qt), (shared, left))) *
            hCharacter B
              (termOneD1LayoutFrequency data ((pref, Qt), (shared, left)))
              (termOneD1LayoutFrequency data
                (termOneD1StaticSourceLayout data static))) * g shared left := by
          apply Finset.sum_congr rfl
          intro shared _
          rw [Finset.sum_comm]
    _ = _ := by
          apply Finset.sum_congr rfl
          intro shared _
          apply Finset.sum_congr rfl
          intro left _
          rw [← Finset.sum_mul]
          rw [termOneD1_sum_Qt_prefCoeff_mul_staticCharacter_eq_prefixFourierCoeff
            data B hB F static shared left]
          obtain ⟨hshared, hleft⟩ :=
            termOneD1StaticSourceLayout_role_eq_zero data static
          rw [hshared, hleft]
          have hroleZero :
              Fin.append (termOneSharedTail (termOneD1ZeroShared data))
                  (termOneLeftTail (termOneD1ZeroLeft data)) =
                (0 : Fin
                    ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                        data.HN.carriers.d0Right) +
                      (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                        data.HN.carriers.phi5 + data.HN.carriers.phi6)) → V) := by
            funext i
            refine Fin.addCases ?_ ?_ i
            · intro j
              refine Fin.addCases ?_ ?_ j
              · intro k
                exact Fin.addCases
                  (fun _ => by simp [Fin.append, termOneSharedTail,
                    termOneD1ZeroShared])
                  (fun _ => by simp [Fin.append, termOneSharedTail,
                    termOneD1ZeroShared]) k
              · intro k
                simp [Fin.append, termOneSharedTail, termOneD1ZeroShared]
            · intro j
              refine Fin.addCases ?_ ?_ j
              · intro k
                refine Fin.addCases ?_ ?_ k
                · intro m
                  exact Fin.addCases
                    (fun _ => by simp [Fin.append, termOneLeftTail,
                      termOneD1ZeroLeft])
                    (fun _ => by simp [Fin.append, termOneLeftTail,
                      termOneD1ZeroLeft]) m
                · intro m
                  simp [Fin.append, termOneLeftTail, termOneD1ZeroLeft]
              · intro k
                simp [Fin.append, termOneLeftTail, termOneD1ZeroLeft]
          rw [hroleZero, hCharacter_zero_vertex, one_mul]

open Boolean
/-- The signed row-zero sum of the Term₁ D1 aggregate at a fixed static assignment: the sum over
layout indices `x` of the Fourier coefficient at `x` times its row-zero static character, weighted
by the row-two live coefficient at `liveFreq` translated by the role of `x`. -/
noncomputable def termOneD1FixedStaticSignedLiveSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (liveFreq : termOneD1LiveIndex data → V) : ℝ :=
  ∑ x : termOneD1LayoutIndex data V,
    fourierCoeff B (theorem213ZoomLevelTable F idx)
          (termOneD1LayoutFrequency data x) *
        hCharacter B (termOneD1LayoutRowZeroStaticShift data x) static *
      termOneD1RowTwoFixedStaticLiveCoeff data B F static
        (fun live => liveFreq live +
          termOneLiveFreqOfRoles data x.2.1 x.2.2
            ({ Z := 0, B := 0 } :
              Eq29.ClearedFrequency.TermOneFreq V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4) live)


end Grassmann.Pseudorandom
