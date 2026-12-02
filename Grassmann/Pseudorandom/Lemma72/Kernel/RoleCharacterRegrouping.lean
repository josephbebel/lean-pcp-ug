import Grassmann.Pseudorandom.Eq30.SourceRoles
import Grassmann.Pseudorandom.Basis26.FirstRow.Normalization
import Grassmann.Pseudorandom.Basis26.ThirdRow.Normalization
import Grassmann.Pseudorandom.Theorem215.Reindexing.K3StaticPairFubiniDisintegration
import Grassmann.Pseudorandom.Lemma72.CountTransport
import Grassmann.Pseudorandom.Lemma72.Kernel.FullAssignmentCovariance

/-!
# Regrouping the role characters in Lemma 7.2

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). `K₁` and `K₃` are the §7 live variables of the factors
`λ₁` (matrix `M₁`) and `λ₃` (matrix `M₃`) of the first term `Term₁` of equation (30), and the
*roles* are the eleven frequency blocks `W, Y, Z, B, P, T, Q, N, S, D, X` of equation (29). The
two `K₁`/`K₃` source characters factor across these roles (`termOneRolePairCharacter_factor`).
The shared `(W,Y,D)` roles (read by both factors) keep the signed pair of assignment readouts;
the `K₁`-private `(Q,N,P,T)` and `K₃`-residual `(Z,B,S,X)` roles are kept separate until
character orthogonality is applied. Summing over the roles then imposes the role equations
(`sum_termOneRolePairCharacter_eq_orthogonalityProduct`). The file proves this sum for the
source role counts, transports it to the normal-form counts, and states the corresponding
identities in form-(18) coordinates. "Clean" live assignments are those on the live index
`CleanKVariableIndex`, after the `σ(·)` shifts have been removed.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The unnormalized zero-frequency indicator produced by summing a character
over its complete frequency space. -/
noncomputable def characterZeroMass
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Zero V]
    (x : HVertex ι V) : ℝ :=
  (Fintype.card (HVertex ι V) : ℝ) * (if x = 0 then 1 else 0)

/-- Unnormalized character orthogonality against the zero assignment. -/
theorem sum_hCharacter_eq_card_mul_if_zero
    {ι : Type*} {V : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (x : HVertex ι V) :
    (∑ frequency : ι → V, hCharacter B frequency x) =
      characterZeroMass x := by
  unfold characterZeroMass
  rw [← sum_hCharacter_mul_hCharacter_eq_card_mul_if B hB x 0]
  apply Finset.sum_congr rfl
  intro frequency _
  simp [hCharacter, walsh]

/-- Read a clean live assignment on the seven `K₃` target-image coordinates
`a_{Σ₁}, …, a_{Σ₄}, (p+q)_{Δ₀'}, (p+q)_{Δ₀''}, (p+q)_{Δ₁}`. -/
noncomputable def eq29ClearedK3TargetPReadout
    {V : Type v}
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (assignment :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 → V) :
    Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V :=
  fun k => assignment
    (eq29ClearedK3TargetP
      (sigma1 := sigma1) (sigma2 := sigma2)
      (sigma3 := sigma3) (sigma4 := sigma4)
      (phi5 := phi5) (phi6 := phi6) (psi7a := psi7a)
      (d0Right := d0Right) (delta1 := delta1) k)

/-- Read a clean live assignment on the complement of the K₃ target image. -/
noncomputable def eq29ClearedK3TargetPComplementReadout
    {V : Type v}
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (assignment :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 → V) :
    eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a d0Right delta1 → V :=
  fun k => assignment k.1

/-- The K₃ target/complement assembly factors its character into the selected
K₃ source readout and the complementary live-coordinate readout. -/
theorem hCharacter_eq29ClearedK3TargetPAssemble
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (selected :
      Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V)
    (complement :
      eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a d0Right delta1 → V)
    (assignment :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 → V) :
    hCharacter B
        (eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 selected complement)
        assignment =
      hCharacter B selected
          (eq29ClearedK3TargetPReadout sigma1 sigma2 sigma3 sigma4
            phi5 phi6 psi7a d0Right delta1 assignment) *
        hCharacter B complement
          (eq29ClearedK3TargetPComplementReadout sigma1 sigma2 sigma3
            sigma4 phi5 phi6 psi7a d0Right delta1 assignment) := by
  classical
  unfold eq29ClearedK3TargetPAssemble
  unfold eq29ClearedK3TargetPReadout
    eq29ClearedK3TargetPComplementReadout
  rw [hCharacter_comp_sumEquiv]
  apply congrArg₂ (· * ·)
  · rw [hCharacter_comp_equiv B
      (eq29ClearedK3TargetPRangeEquiv sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a d0Right delta1)]
    simp
  · rfl

/-- The K₁ role readout of a cleaned form-(18) live assignment. -/
noncomputable def termOneD1K1RoleReadout
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (assignment : termOneD1LiveIndex data → V) :
    Eq29.ClearedK1Index data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 → V :=
  tupleLinearMapAction
    (eq29ClearedK1Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6
      data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1)
    assignment

/-- The K₃ target-image readout of a cleaned form-(18) live assignment. -/
noncomputable def termOneD1K3RoleReadout
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (assignment : termOneD1LiveIndex data → V) :
    Eq29.ClearedK3Index data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 → V :=
  eq29ClearedK3TargetPReadout data.HN.carriers.sigma1
    data.HN.carriers.sigma2 data.HN.carriers.sigma3
    data.HN.carriers.sigma4 data.HN.carriers.phi5
    data.HN.carriers.phi6 data.HN.carriers.psi7a
    data.HN.carriers.d0Right data.HN.carriers.delta1 assignment

/-- The complementary K₃ readout retained after the eleven role blocks. -/
noncomputable def termOneD1K3ComplementReadout
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (assignment : termOneD1LiveIndex data → V) :
    eq29ClearedK3TargetPComplement data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 → V :=
  eq29ClearedK3TargetPComplementReadout data.HN.carriers.sigma1
    data.HN.carriers.sigma2 data.HN.carriers.sigma3
    data.HN.carriers.sigma4 data.HN.carriers.phi5
    data.HN.carriers.phi6 data.HN.carriers.psi7a
    data.HN.carriers.d0Right data.HN.carriers.delta1 assignment

/-- The original cleaned K₁ role source is the paper source with the forced
residual slots restored; the latter remain irrelevant to K₁. -/
theorem termOneK1SourceOfRoles_eq_paperSource
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1) :
    termOneK1SourceOfRoles data shared left
        ({ Z := 0, B := 0 } :
          Eq29.ClearedFrequency.TermOneFreq V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4) =
      Eq29.PaperFrequency.termOneK1SourceOfRoles shared left residual := by
  funext k
  rcases k with (((i | i) | i) | i) | ((i | i) | i) <;>
    simp [termOneK1SourceOfRoles,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.PaperFrequency.termOneK1SourceOfRoles,
      Eq29.PaperFrequency.kSourceFourOfProduct,
      Eq29.PaperFrequency.productEquivTermOneRoles,
      eq29PaperK1SourceOf, eq29ClearedK1SourceOf,
      Eq29.PaperFrequency.ofProduct, ← add_assoc,
      add_self_eq_zero_of_f2]

/-- The seven-block `Sum.elim` scatter of the K₁ role source is independent
of the residual role, as in `termOneK1SourceOfRoles_residual_irrel`. -/
theorem termOneK1SourceOfRoles_eq_sumElim
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
    (residual : Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1) :
    Eq29.PaperFrequency.termOneK1SourceOfRoles shared left residual =
      Sum.elim
        (Sum.elim (Sum.elim (Sum.elim shared.W shared.Y) left.P) left.T)
        (Sum.elim (Sum.elim left.Q shared.D) left.N) := by
  rcases shared with ⟨W, Y, D⟩
  rcases left with ⟨Q, N, P, T⟩
  rcases residual with ⟨Z, Bfreq, S, X⟩
  funext k
  rcases k with (((i | i) | i) | i) | ((i | i) | i) <;>
    simp [Eq29.PaperFrequency.termOneK1SourceOfRoles,
      Eq29.PaperFrequency.kSourceFourOfProduct,
      Eq29.PaperFrequency.productEquivTermOneRoles,
      eq29PaperK1SourceOf, eq29ClearedK1SourceOf,
      Eq29.PaperFrequency.ofProduct, ← add_assoc,
      add_self_eq_zero_of_f2]

/-- The seven-block `Sum.elim` scatter of the K₃ role source is independent
of the left role, as in `termOneK3SourceOfRoles_left_irrel`. -/
theorem termOneK3SourceOfRoles_eq_sumElim
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
    (residual : Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1) :
    Eq29.PaperFrequency.termOneK3SourceOfRoles shared left residual =
      Sum.elim
        (Sum.elim (Sum.elim (Sum.elim shared.W shared.Y) residual.Z) residual.B)
        (Sum.elim (Sum.elim residual.S shared.D) residual.X) := by
  rcases shared with ⟨W, Y, D⟩
  rcases left with ⟨Q, N, P, T⟩
  rcases residual with ⟨Z, Bfreq, S, X⟩
  funext k
  rcases k with (((i | i) | i) | i) | ((i | i) | i) <;>
    simp [Eq29.PaperFrequency.termOneK3SourceOfRoles,
      Eq29.PaperFrequency.kSourceFourOfProduct,
      Eq29.PaperFrequency.productEquivTermOneRoles,
      eq29ClearedK3SourceOf, Eq29.PaperFrequency.ofProduct]

/-- The complete K₁/K₃ source-character product, factored as a signed product over the eleven
paper roles. -/
theorem termOneRolePairCharacter_factor
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
    (residual :
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1)
    (first :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)
    (third :
      Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V) :
    hCharacter B
          (Eq29.PaperFrequency.termOneK1SourceOfRoles shared left residual)
          first *
        hCharacter B
          (Eq29.PaperFrequency.termOneK3SourceOfRoles shared left residual)
          third =
      hCharacter B shared.W
          (fun i => first (eq29ClearedK1_Y1 i) +
            third (eq29ClearedK3_A1 i)) *
        hCharacter B shared.Y
          (fun i => first (eq29ClearedK1_Y2 i) +
            third (eq29ClearedK3_A2 i)) *
        hCharacter B shared.D
          (fun i => first (eq29ClearedK1_P0pp i) +
            third (eq29ClearedK3_PQ0pp i)) *
        hCharacter B left.Q (fun i => first (eq29ClearedK1_P0 i)) *
        hCharacter B left.N (fun i => first (eq29ClearedK1_P1 i)) *
        hCharacter B left.P (fun i => first (eq29ClearedK1_Y5 i)) *
        hCharacter B left.T (fun i => first (eq29ClearedK1_Y6 i)) *
        hCharacter B residual.Z (fun i => third (eq29ClearedK3_A3 i)) *
        hCharacter B residual.B (fun i => third (eq29ClearedK3_A4 i)) *
        hCharacter B residual.S (fun i => third (eq29ClearedK3_PQ0 i)) *
        hCharacter B residual.X (fun i => third (eq29ClearedK3_PQ1 i)) := by
  rcases shared with ⟨W, Y, D⟩
  rcases left with ⟨Q, N, P, T⟩
  rcases residual with ⟨Z, Bfreq, S, X⟩
  have hfirst :
      Eq29.PaperFrequency.termOneK1SourceOfRoles
          ⟨W, Y, D⟩ ⟨Q, N, P, T⟩ ⟨Z, Bfreq, S, X⟩ =
        Sum.elim
          (Sum.elim (Sum.elim (Sum.elim W Y) P) T)
          (Sum.elim (Sum.elim Q D) N) := by
    funext k
    rcases k with (((i | i) | i) | i) | ((i | i) | i) <;>
      simp [Eq29.PaperFrequency.termOneK1SourceOfRoles,
        Eq29.PaperFrequency.kSourceFourOfProduct,
        Eq29.PaperFrequency.productEquivTermOneRoles,
        eq29PaperK1SourceOf, eq29ClearedK1SourceOf,
        Eq29.PaperFrequency.ofProduct, ← add_assoc,
        add_self_eq_zero_of_f2]
  have hthird :
      Eq29.PaperFrequency.termOneK3SourceOfRoles
          ⟨W, Y, D⟩ ⟨Q, N, P, T⟩ ⟨Z, Bfreq, S, X⟩ =
        Sum.elim
          (Sum.elim (Sum.elim (Sum.elim W Y) Z) Bfreq)
          (Sum.elim (Sum.elim S D) X) := by
    funext k
    rcases k with (((i | i) | i) | i) | ((i | i) | i) <;>
      simp [Eq29.PaperFrequency.termOneK3SourceOfRoles,
        Eq29.PaperFrequency.kSourceFourOfProduct,
        Eq29.PaperFrequency.productEquivTermOneRoles,
        eq29ClearedK3SourceOf, Eq29.PaperFrequency.ofProduct]
  rw [hfirst, hthird]
  simp only [hCharacter, Fintype.prod_sum_type]
  simp only [walsh_add_right, Finset.prod_mul_distrib]
  simp only [Sum.elim_inl, Sum.elim_inr, eq29ClearedK1_Y1,
    eq29ClearedK1_Y2, eq29ClearedK1_Y5, eq29ClearedK1_Y6,
    eq29ClearedK1_P0, eq29ClearedK1_P0pp, eq29ClearedK1_P1,
    eq29ClearedK3_A1, eq29ClearedK3_A2, eq29ClearedK3_A3,
    eq29ClearedK3_A4, eq29ClearedK3_PQ0, eq29ClearedK3_PQ0pp,
    eq29ClearedK3_PQ1]
  ring

/-- A tuple character evaluated at the zero point is `1`. -/
theorem hCharacter_apply_zero
    {ι : Type*} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (T : ι → V) :
    hCharacter B T (0 : HVertex ι V) = 1 := by
  unfold hCharacter walsh
  simp

/-- The same fact stated at the syntactic shape `fun _ => 0` produced by
`simp only [Pi.zero_apply]` on a zero-argument character, rather than the
literal `0 : HVertex ι V` notation. -/
theorem hCharacter_const_zero
    {ι : Type*} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (T : ι → V) :
    hCharacter B T (fun _ => (0 : V)) = 1 :=
  hCharacter_apply_zero B T

/-- The K₁ source character alone factors over the seven role blocks it involves (shared
`W,Y,D` and left `Q,N,P,T`). This is `termOneRolePairCharacter_factor` specialized to
`third := 0`.
-/
theorem hCharacter_termOneK1SourceOfRoles
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
    (residual :
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1)
    (first :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V) :
    hCharacter B
        (Eq29.PaperFrequency.termOneK1SourceOfRoles shared left residual)
        first =
      hCharacter B shared.W (fun i => first (eq29ClearedK1_Y1 i)) *
        hCharacter B shared.Y (fun i => first (eq29ClearedK1_Y2 i)) *
        hCharacter B shared.D (fun i => first (eq29ClearedK1_P0pp i)) *
        hCharacter B left.Q (fun i => first (eq29ClearedK1_P0 i)) *
        hCharacter B left.N (fun i => first (eq29ClearedK1_P1 i)) *
        hCharacter B left.P (fun i => first (eq29ClearedK1_Y5 i)) *
        hCharacter B left.T (fun i => first (eq29ClearedK1_Y6 i)) := by
  have h :=
    termOneRolePairCharacter_factor B shared left residual first
      (0 :
        Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
          delta1 → V)
  simp only [Pi.zero_apply, add_zero, hCharacter_apply_zero, hCharacter_const_zero,
    mul_one] at h
  rw [h]

/-- The signed sum over the shared, K₁-private and K₃-residual records equals the eleven nested
paper-role sums. Lemma 7.2 applies blockwise character orthogonality to the latter. -/
theorem sum_termOneRolePairCharacter_eq_roleSums
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (first :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)
    (third :
      Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V) :
    (∑ shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right,
      ∑ left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6,
        ∑ residual :
            Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1,
          hCharacter B
              (Eq29.PaperFrequency.termOneK1SourceOfRoles shared left residual)
              first *
            hCharacter B
              (Eq29.PaperFrequency.termOneK3SourceOfRoles shared left residual)
              third) =
      ∑ W : Fin sigma1 → V,
      ∑ Y : Fin sigma2 → V,
      ∑ D : Fin d0Right → V,
      ∑ Q : Fin psi7a → V,
      ∑ N : Fin delta1 → V,
      ∑ P : Fin phi5 → V,
      ∑ T : Fin phi6 → V,
      ∑ Z : Fin sigma3 → V,
      ∑ Bfreq : Fin sigma4 → V,
      ∑ S : Fin psi7a → V,
      ∑ X : Fin delta1 → V,
        hCharacter B W
            (fun i => first (eq29ClearedK1_Y1 i) +
              third (eq29ClearedK3_A1 i)) *
          hCharacter B Y
            (fun i => first (eq29ClearedK1_Y2 i) +
              third (eq29ClearedK3_A2 i)) *
          hCharacter B D
            (fun i => first (eq29ClearedK1_P0pp i) +
              third (eq29ClearedK3_PQ0pp i)) *
          hCharacter B Q (fun i => first (eq29ClearedK1_P0 i)) *
          hCharacter B N (fun i => first (eq29ClearedK1_P1 i)) *
          hCharacter B P (fun i => first (eq29ClearedK1_Y5 i)) *
          hCharacter B T (fun i => first (eq29ClearedK1_Y6 i)) *
          hCharacter B Z (fun i => third (eq29ClearedK3_A3 i)) *
          hCharacter B Bfreq (fun i => third (eq29ClearedK3_A4 i)) *
          hCharacter B S (fun i => third (eq29ClearedK3_PQ0 i)) *
          hCharacter B X (fun i => third (eq29ClearedK3_PQ1 i)) := by
  calc
    _ = ∑ roles :
          Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
            (Eq29.ClearedFrequency.TermOneLeft V
                psi7a delta1 phi5 phi6 ×
              Eq29.PaperFrequency.TermOneResidual V
                sigma3 sigma4 psi7a delta1),
        hCharacter B
            (Eq29.PaperFrequency.termOneK1SourceOfRoles
              roles.1 roles.2.1 roles.2.2)
            first *
          hCharacter B
            (Eq29.PaperFrequency.termOneK3SourceOfRoles
              roles.1 roles.2.1 roles.2.2)
            third := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro shared _
      rw [Fintype.sum_prod_type]
    _ = _ := by
      rw [Fintype.sum_equiv
        ((Eq29.ClearedFrequency.termOneSharedEquivTuple
            V sigma1 sigma2 d0Right).prodCongr
          ((Eq29.ClearedFrequency.termOneLeftEquivTuple
              V psi7a delta1 phi5 phi6).prodCongr
            (Eq29.PaperFrequency.termOneResidualEquivTuple
              V sigma3 sigma4 psi7a delta1)))
        (fun roles =>
          hCharacter B
              (Eq29.PaperFrequency.termOneK1SourceOfRoles
                roles.1 roles.2.1 roles.2.2)
              first *
            hCharacter B
              (Eq29.PaperFrequency.termOneK3SourceOfRoles
                roles.1 roles.2.1 roles.2.2)
              third)
        (fun roles =>
          hCharacter B
              (Eq29.PaperFrequency.termOneK1SourceOfRoles
                ⟨roles.1.1, roles.1.2.1, roles.1.2.2⟩
                ⟨roles.2.1.1, roles.2.1.2.1,
                  roles.2.1.2.2.1, roles.2.1.2.2.2⟩
                ⟨roles.2.2.1, roles.2.2.2.1,
                  roles.2.2.2.2.1, roles.2.2.2.2.2⟩)
              first *
            hCharacter B
              (Eq29.PaperFrequency.termOneK3SourceOfRoles
                ⟨roles.1.1, roles.1.2.1, roles.1.2.2⟩
                ⟨roles.2.1.1, roles.2.1.2.1,
                  roles.2.1.2.2.1, roles.2.1.2.2.2⟩
                ⟨roles.2.2.1, roles.2.2.2.1,
                  roles.2.2.2.2.1, roles.2.2.2.2.2⟩)
              third)
        (fun roles => rfl)]
      simp only [Fintype.sum_prod_type]
      simp_rw [termOneRolePairCharacter_factor]

/-- The eight zero-frequency masses contributed by the M₁-private
`(Q,N,P,T)` and M₃-residual `(Z,B,S,X)` roles.  The shared `(W,Y,D)` roles
are absent: Lemma 7.2 fixes them before applying character
orthogonality to these two private blocks. -/
noncomputable def termOnePrivateResidualOrthogonalityProduct
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (first :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)
    (third :
      Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V) : ℝ :=
  characterZeroMass (fun i => first (eq29ClearedK1_P0 i)) *
    characterZeroMass (fun i => first (eq29ClearedK1_P1 i)) *
    characterZeroMass (fun i => first (eq29ClearedK1_Y5 i)) *
    characterZeroMass (fun i => first (eq29ClearedK1_Y6 i)) *
    characterZeroMass (fun i => third (eq29ClearedK3_A3 i)) *
    characterZeroMass (fun i => third (eq29ClearedK3_A4 i)) *
    characterZeroMass (fun i => third (eq29ClearedK3_PQ0 i)) *
    characterZeroMass (fun i => third (eq29ClearedK3_PQ1 i))

/-- With the paper's shared `(W,Y,D)` block fixed, summing the four
M₁-private and four M₃-residual roles leaves the three signed shared
characters and imposes exactly the eight private zero-readout equations. -/
theorem sum_termOnePrivateResidualPairCharacter_eq_shared_mul_orthogonality
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shared :
      Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right)
    (first :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)
    (third :
      Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V) :
    (∑ left : Eq29.ClearedFrequency.TermOneLeft V
          psi7a delta1 phi5 phi6,
      ∑ residual : Eq29.PaperFrequency.TermOneResidual V
          sigma3 sigma4 psi7a delta1,
        hCharacter B
            (Eq29.PaperFrequency.termOneK1SourceOfRoles shared left residual)
            first *
          hCharacter B
            (Eq29.PaperFrequency.termOneK3SourceOfRoles shared left residual)
            third) =
      hCharacter B shared.W
          (fun i => first (eq29ClearedK1_Y1 i) +
            third (eq29ClearedK3_A1 i)) *
        hCharacter B shared.Y
          (fun i => first (eq29ClearedK1_Y2 i) +
            third (eq29ClearedK3_A2 i)) *
        hCharacter B shared.D
          (fun i => first (eq29ClearedK1_P0pp i) +
            third (eq29ClearedK3_PQ0pp i)) *
        termOnePrivateResidualOrthogonalityProduct first third := by
  calc
    _ = ∑ roles :
          Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
            Eq29.PaperFrequency.TermOneResidual V
              sigma3 sigma4 psi7a delta1,
        hCharacter B
            (Eq29.PaperFrequency.termOneK1SourceOfRoles
              shared roles.1 roles.2)
            first *
          hCharacter B
            (Eq29.PaperFrequency.termOneK3SourceOfRoles
              shared roles.1 roles.2)
            third := by
      rw [Fintype.sum_prod_type]
    _ = _ := by
      rw [Fintype.sum_equiv
        ((Eq29.ClearedFrequency.termOneLeftEquivTuple
            V psi7a delta1 phi5 phi6).prodCongr
          (Eq29.PaperFrequency.termOneResidualEquivTuple
            V sigma3 sigma4 psi7a delta1))
        (fun roles =>
          hCharacter B
              (Eq29.PaperFrequency.termOneK1SourceOfRoles
                shared roles.1 roles.2)
              first *
            hCharacter B
              (Eq29.PaperFrequency.termOneK3SourceOfRoles
                shared roles.1 roles.2)
              third)
        (fun roles =>
          hCharacter B
              (Eq29.PaperFrequency.termOneK1SourceOfRoles
                shared
                ⟨roles.1.1, roles.1.2.1,
                  roles.1.2.2.1, roles.1.2.2.2⟩
                ⟨roles.2.1, roles.2.2.1,
                  roles.2.2.2.1, roles.2.2.2.2⟩)
              first *
            hCharacter B
              (Eq29.PaperFrequency.termOneK3SourceOfRoles
                shared
                ⟨roles.1.1, roles.1.2.1,
                  roles.1.2.2.1, roles.1.2.2.2⟩
                ⟨roles.2.1, roles.2.2.1,
                  roles.2.2.2.1, roles.2.2.2.2⟩)
              third)
        (fun roles => rfl)]
      simp only [Fintype.sum_prod_type]
      simp_rw [termOneRolePairCharacter_factor]
      unfold termOnePrivateResidualOrthogonalityProduct
      simp_rw [← Finset.mul_sum]
      rw [sum_hCharacter_eq_card_mul_if_zero B hB]
      repeat'
        simp_rw [← Finset.sum_mul]
        simp_rw [← Finset.mul_sum]
        rw [sum_hCharacter_eq_card_mul_if_zero B hB]
      ring

/-- The product of the eleven orthogonality masses imposed by the Lemma 7.2
K₁/K₃ role characters. -/
noncomputable def termOneRoleOrthogonalityProduct
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (first :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)
    (third :
      Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V) : ℝ :=
  characterZeroMass (fun i => first (eq29ClearedK1_Y1 i) +
      third (eq29ClearedK3_A1 i)) *
    characterZeroMass (fun i => first (eq29ClearedK1_Y2 i) +
      third (eq29ClearedK3_A2 i)) *
    characterZeroMass (fun i => first (eq29ClearedK1_P0pp i) +
      third (eq29ClearedK3_PQ0pp i)) *
    characterZeroMass (fun i => first (eq29ClearedK1_P0 i)) *
    characterZeroMass (fun i => first (eq29ClearedK1_P1 i)) *
    characterZeroMass (fun i => first (eq29ClearedK1_Y5 i)) *
    characterZeroMass (fun i => first (eq29ClearedK1_Y6 i)) *
    characterZeroMass (fun i => third (eq29ClearedK3_A3 i)) *
    characterZeroMass (fun i => third (eq29ClearedK3_A4 i)) *
    characterZeroMass (fun i => third (eq29ClearedK3_PQ0 i)) *
    characterZeroMass (fun i => third (eq29ClearedK3_PQ1 i))

/-- The eleven role support conditions read on cleaned form-(18) live
assignments. -/
noncomputable def termOneD1RoleOrthogonalityProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (first third : termOneD1LiveIndex data → V) : ℝ :=
  termOneRoleOrthogonalityProduct
    (termOneD1K1RoleReadout data first)
    (termOneD1K3RoleReadout data third)

/-- Summing the complete signed K₁/K₃ character over all eleven paper roles
imposes the three shared readout equations and the eight private/residual
zero-readout equations. -/
theorem sum_termOneRolePairCharacter_eq_orthogonalityProduct
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (first :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)
    (third :
      Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V) :
    (∑ shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right,
      ∑ left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6,
        ∑ residual :
            Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1,
          hCharacter B
              (Eq29.PaperFrequency.termOneK1SourceOfRoles shared left residual)
              first *
            hCharacter B
              (Eq29.PaperFrequency.termOneK3SourceOfRoles shared left residual)
              third) =
      termOneRoleOrthogonalityProduct first third := by
  unfold termOneRoleOrthogonalityProduct
  rw [sum_termOneRolePairCharacter_eq_roleSums]
  simp_rw [← Finset.mul_sum]
  rw [sum_hCharacter_eq_card_mul_if_zero B hB]
  repeat'
    simp_rw [← Finset.sum_mul]
    simp_rw [← Finset.mul_sum]
    rw [sum_hCharacter_eq_card_mul_if_zero B hB]
  rw [← Finset.sum_mul]
  rw [sum_hCharacter_eq_card_mul_if_zero B hB]

/-- On the static form-(18) side, summing all eleven roles and the K₃
complement imposes the eleven role equations and the remaining complementary
K₃ zero-readout equation. -/
theorem sum_termOneD1RoleComplementCharacters_eq_orthogonalityProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (first third : termOneD1LiveIndex data → V) :
    (∑ shared : Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right,
      ∑ left : Eq29.ClearedFrequency.TermOneLeft V
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6,
        hCharacter B (termOneD1RoleLiveShift data (shared, left)) first *
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
            ∑ complement : eq29ClearedK3TargetPComplement
              data.HN.carriers.sigma1 data.HN.carriers.sigma2
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.phi5 data.HN.carriers.phi6
              data.HN.carriers.psi7a data.HN.carriers.d0Right
              data.HN.carriers.delta1 → V,
              hCharacter B
                (eq29ClearedK3TargetPAssemble
                  data.HN.carriers.sigma1 data.HN.carriers.sigma2
                  data.HN.carriers.sigma3 data.HN.carriers.sigma4
                  data.HN.carriers.phi5 data.HN.carriers.phi6
                  data.HN.carriers.psi7a data.HN.carriers.d0Right
                  data.HN.carriers.delta1
                  (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
                    ({ Q := 0, N := 0, P := 0, T := 0 } :
                      Eq29.ClearedFrequency.TermOneLeft V
                        data.HN.carriers.psi7a data.HN.carriers.delta1
                        data.HN.carriers.phi5 data.HN.carriers.phi6)
                    residual)
                  complement)
                third) =
      termOneD1RoleOrthogonalityProduct data first third *
        characterZeroMass (termOneD1K3ComplementReadout data third) := by
  simp_rw [Finset.mul_sum]
  simp_rw [hCharacter_eq29ClearedK3TargetPAssemble]
  unfold termOneD1RoleLiveShift
  simp_rw [termOneLiveFreqOfRoles_eq_dualFrequencyAction_K1Map]
  simp_rw [← hCharacter_tupleLinearMapAction]
  have paperRoleCharacterPair
      (shared : Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right)
      (left : Eq29.ClearedFrequency.TermOneLeft V
        data.HN.carriers.psi7a data.HN.carriers.delta1
        data.HN.carriers.phi5 data.HN.carriers.phi6)
      (residual : Eq29.PaperFrequency.TermOneResidual V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.psi7a data.HN.carriers.delta1) :
      hCharacter B
            (termOneK1SourceOfRoles data shared left
              ({ Z := 0, B := 0 } :
                Eq29.ClearedFrequency.TermOneFreq V
                  data.HN.carriers.sigma3 data.HN.carriers.sigma4))
            (termOneD1K1RoleReadout data first) *
          hCharacter B
            (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
              ({ Q := 0, N := 0, P := 0, T := 0 } :
                Eq29.ClearedFrequency.TermOneLeft V
                  data.HN.carriers.psi7a data.HN.carriers.delta1
                  data.HN.carriers.phi5 data.HN.carriers.phi6)
              residual)
            (termOneD1K3RoleReadout data third) =
        hCharacter B
            (Eq29.PaperFrequency.termOneK1SourceOfRoles
              shared left residual)
            (termOneD1K1RoleReadout data first) *
          hCharacter B
            (Eq29.PaperFrequency.termOneK3SourceOfRoles
              shared left residual)
            (termOneD1K3RoleReadout data third) := by
    rw [termOneK1SourceOfRoles_eq_paperSource data shared left residual]
    rw [Eq29.PaperFrequency.termOneK3SourceOfRoles_left_irrel
      shared
      ({ Q := 0, N := 0, P := 0, T := 0 } :
        Eq29.ClearedFrequency.TermOneLeft V
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6)
      left residual]
  change
    (∑ shared, ∑ left, ∑ residual, ∑ complement,
      hCharacter B
            (termOneK1SourceOfRoles data shared left
              ({ Z := 0, B := 0 } :
                Eq29.ClearedFrequency.TermOneFreq V
                  data.HN.carriers.sigma3 data.HN.carriers.sigma4))
            (termOneD1K1RoleReadout data first) *
        (hCharacter B
            (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
              ({ Q := 0, N := 0, P := 0, T := 0 } :
                Eq29.ClearedFrequency.TermOneLeft V
                  data.HN.carriers.psi7a data.HN.carriers.delta1
                  data.HN.carriers.phi5 data.HN.carriers.phi6)
              residual)
            (termOneD1K3RoleReadout data third) *
          hCharacter B complement
            (termOneD1K3ComplementReadout data third))) = _
  have regroupCharacterFactors (a b c : ℝ) :
      a * (b * c) = (a * b) * c := by
    ring
  simp_rw [regroupCharacterFactors]
  simp_rw [paperRoleCharacterPair]
  simp_rw [← Finset.mul_sum]
  simp_rw [sum_hCharacter_eq_card_mul_if_zero B hB]
  repeat'
    simp_rw [← Finset.sum_mul]
  rw [sum_termOneRolePairCharacter_eq_orthogonalityProduct B hB]
  rfl

/-- The orthogonality step of Lemma 7.2 with the shared `(W,Y,D)` frequency fixed, in static
form-(18) coordinates: the shared `(W,Y,D)` characters remain signed, the eight
private/residual roles impose their zero-readout equations, and the sum over the K₃ complement
is taken separately. -/
theorem sum_termOneD1PrivateResidualComplementCharacters_eq_shared_mul
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (first third : termOneD1LiveIndex data → V) :
    (∑ left : Eq29.ClearedFrequency.TermOneLeft V
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6,
      hCharacter B (termOneD1RoleLiveShift data (shared, left)) first *
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.psi7a data.HN.carriers.delta1,
          ∑ complement : eq29ClearedK3TargetPComplement
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.phi5 data.HN.carriers.phi6
            data.HN.carriers.psi7a data.HN.carriers.d0Right
            data.HN.carriers.delta1 → V,
            hCharacter B
              (eq29ClearedK3TargetPAssemble
                data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.phi5 data.HN.carriers.phi6
                data.HN.carriers.psi7a data.HN.carriers.d0Right
                data.HN.carriers.delta1
                (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
                  ({ Q := 0, N := 0, P := 0, T := 0 } :
                    Eq29.ClearedFrequency.TermOneLeft V
                      data.HN.carriers.psi7a data.HN.carriers.delta1
                      data.HN.carriers.phi5 data.HN.carriers.phi6)
                  residual)
                complement)
              third) =
      hCharacter B shared.W
          (fun i =>
            termOneD1K1RoleReadout data first (eq29ClearedK1_Y1 i) +
              termOneD1K3RoleReadout data third (eq29ClearedK3_A1 i)) *
        hCharacter B shared.Y
          (fun i =>
            termOneD1K1RoleReadout data first (eq29ClearedK1_Y2 i) +
              termOneD1K3RoleReadout data third (eq29ClearedK3_A2 i)) *
        hCharacter B shared.D
          (fun i =>
            termOneD1K1RoleReadout data first (eq29ClearedK1_P0pp i) +
              termOneD1K3RoleReadout data third (eq29ClearedK3_PQ0pp i)) *
        termOnePrivateResidualOrthogonalityProduct
          (termOneD1K1RoleReadout data first)
          (termOneD1K3RoleReadout data third) *
        characterZeroMass (termOneD1K3ComplementReadout data third) := by
  simp_rw [Finset.mul_sum]
  simp_rw [hCharacter_eq29ClearedK3TargetPAssemble]
  unfold termOneD1RoleLiveShift
  simp_rw [termOneLiveFreqOfRoles_eq_dualFrequencyAction_K1Map]
  simp_rw [← hCharacter_tupleLinearMapAction]
  have paperRoleCharacterPair
      (left : Eq29.ClearedFrequency.TermOneLeft V
        data.HN.carriers.psi7a data.HN.carriers.delta1
        data.HN.carriers.phi5 data.HN.carriers.phi6)
      (residual : Eq29.PaperFrequency.TermOneResidual V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.psi7a data.HN.carriers.delta1) :
      hCharacter B
            (termOneK1SourceOfRoles data shared left
              ({ Z := 0, B := 0 } :
                Eq29.ClearedFrequency.TermOneFreq V
                  data.HN.carriers.sigma3 data.HN.carriers.sigma4))
            (termOneD1K1RoleReadout data first) *
          hCharacter B
            (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
              ({ Q := 0, N := 0, P := 0, T := 0 } :
                Eq29.ClearedFrequency.TermOneLeft V
                  data.HN.carriers.psi7a data.HN.carriers.delta1
                  data.HN.carriers.phi5 data.HN.carriers.phi6)
              residual)
            (termOneD1K3RoleReadout data third) =
        hCharacter B
            (Eq29.PaperFrequency.termOneK1SourceOfRoles
              shared left residual)
            (termOneD1K1RoleReadout data first) *
          hCharacter B
            (Eq29.PaperFrequency.termOneK3SourceOfRoles
              shared left residual)
            (termOneD1K3RoleReadout data third) := by
    rw [termOneK1SourceOfRoles_eq_paperSource data shared left residual]
    rw [Eq29.PaperFrequency.termOneK3SourceOfRoles_left_irrel
      shared
      ({ Q := 0, N := 0, P := 0, T := 0 } :
        Eq29.ClearedFrequency.TermOneLeft V
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6)
      left residual]
  change
    (∑ left, ∑ residual, ∑ complement,
      hCharacter B
            (termOneK1SourceOfRoles data shared left
              ({ Z := 0, B := 0 } :
                Eq29.ClearedFrequency.TermOneFreq V
                  data.HN.carriers.sigma3 data.HN.carriers.sigma4))
            (termOneD1K1RoleReadout data first) *
        (hCharacter B
            (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
              ({ Q := 0, N := 0, P := 0, T := 0 } :
                Eq29.ClearedFrequency.TermOneLeft V
                  data.HN.carriers.psi7a data.HN.carriers.delta1
                  data.HN.carriers.phi5 data.HN.carriers.phi6)
              residual)
            (termOneD1K3RoleReadout data third) *
          hCharacter B complement
            (termOneD1K3ComplementReadout data third))) = _
  have regroupCharacterFactors (a b c : ℝ) :
      a * (b * c) = (a * b) * c := by
    ring
  simp_rw [regroupCharacterFactors]
  simp_rw [paperRoleCharacterPair]
  simp_rw [← Finset.mul_sum]
  simp_rw [sum_hCharacter_eq_card_mul_if_zero B hB]
  repeat'
    simp_rw [← Finset.sum_mul]
  rw [sum_termOnePrivateResidualPairCharacter_eq_shared_mul_orthogonality
    B hB]

/-- The normal-form role counts and the source role counts give the same
complete eleven-role orthogonality sum, multiplied by a scalar weight that does not depend on
the frequency roles (as after the Fubini step of Lemma 7.2). -/
theorem MainTheorem.Eq30.sum_countedTermOneRolePairCharacter_mul
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (first :
      Eq29.ClearedK1Index
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count → V)
    (third :
      Eq29.ClearedK3Index
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count → V)
    (weight : ℝ) :
    (∑ shared : Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right,
      ∑ left : Eq29.ClearedFrequency.TermOneLeft V
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6,
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
          weight *
            (hCharacter B
                (Eq29.PaperFrequency.termOneK1SourceOfRoles
                  ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
                  ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
                  ((MainTheorem.Eq30.residualCountEquiv data V).symm residual))
                first *
              hCharacter B
                (Eq29.PaperFrequency.termOneK3SourceOfRoles
                  ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
                  ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
                  ((MainTheorem.Eq30.residualCountEquiv data V).symm residual))
                third)) =
      weight * termOneRoleOrthogonalityProduct first third := by
  symm
  rw [← sum_termOneRolePairCharacter_eq_orthogonalityProduct B hB]
  simp_rw [Finset.mul_sum]
  rw [← Equiv.sum_comp
    (MainTheorem.Eq30.sharedCountEquiv data V).symm]
  apply Finset.sum_congr rfl
  intro shared _
  rw [← Equiv.sum_comp
    (MainTheorem.Eq30.leftCountEquiv data V).symm]
  apply Finset.sum_congr rfl
  intro left _
  rw [← Equiv.sum_comp
    (MainTheorem.Eq30.residualCountEquiv data V).symm]

/-- Transport to the normal-form counts of the partial orthogonality step with the shared
`(W,Y,D)` frequency fixed. Only the M₁-private and M₃-residual records are reindexed and summed;
the normal-form shared record stays fixed and its three signed characters remain. -/
theorem MainTheorem.Eq30.sum_countedTermOnePrivateResidualPairCharacter_mul
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (first :
      Eq29.ClearedK1Index
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count → V)
    (third :
      Eq29.ClearedK3Index
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count → V)
    (weight : ℝ) :
    (∑ left : Eq29.ClearedFrequency.TermOneLeft V
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6,
      ∑ residual : Eq29.PaperFrequency.TermOneResidual V
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.psi7a data.HN.carriers.delta1,
        weight *
          (hCharacter B
              (Eq29.PaperFrequency.termOneK1SourceOfRoles
                ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
                ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
                ({ Z := 0, B := 0, S := 0, X := 0 } :
                  Eq29.PaperFrequency.TermOneResidual V
                    data.source.sharedA2.n3 data.source.sharedA2.n4
                    data.source.a7Rank data.source.delta1Count))
              first *
            hCharacter B
              (Eq29.PaperFrequency.termOneK3SourceOfRoles
                ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
                ({ Q := 0, N := 0, P := 0, T := 0 } :
                  Eq29.ClearedFrequency.TermOneLeft V
                    data.source.a7Rank data.source.delta1Count
                    data.source.sharedA2.n5 data.source.sharedA2.n6)
                ((MainTheorem.Eq30.residualCountEquiv data V).symm residual))
              third)) =
      weight *
        (hCharacter B
            ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared).W
            (fun i => first (eq29ClearedK1_Y1 i) +
              third (eq29ClearedK3_A1 i)) *
          hCharacter B
            ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared).Y
            (fun i => first (eq29ClearedK1_Y2 i) +
              third (eq29ClearedK3_A2 i)) *
          hCharacter B
            ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared).D
            (fun i => first (eq29ClearedK1_P0pp i) +
              third (eq29ClearedK3_PQ0pp i)) *
          termOnePrivateResidualOrthogonalityProduct first third) := by
  have hforced
      (left : Eq29.ClearedFrequency.TermOneLeft V
        data.HN.carriers.psi7a data.HN.carriers.delta1
        data.HN.carriers.phi5 data.HN.carriers.phi6)
      (residual : Eq29.PaperFrequency.TermOneResidual V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.psi7a data.HN.carriers.delta1) :
      hCharacter B
            (Eq29.PaperFrequency.termOneK1SourceOfRoles
              ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
              ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
              ({ Z := 0, B := 0, S := 0, X := 0 } :
                Eq29.PaperFrequency.TermOneResidual V
                  data.source.sharedA2.n3 data.source.sharedA2.n4
                  data.source.a7Rank data.source.delta1Count))
            first *
          hCharacter B
            (Eq29.PaperFrequency.termOneK3SourceOfRoles
              ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
              ({ Q := 0, N := 0, P := 0, T := 0 } :
                Eq29.ClearedFrequency.TermOneLeft V
                  data.source.a7Rank data.source.delta1Count
                  data.source.sharedA2.n5 data.source.sharedA2.n6)
              ((MainTheorem.Eq30.residualCountEquiv data V).symm residual))
            third =
        hCharacter B
            (Eq29.PaperFrequency.termOneK1SourceOfRoles
              ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
              ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
              ((MainTheorem.Eq30.residualCountEquiv data V).symm residual))
            first *
          hCharacter B
            (Eq29.PaperFrequency.termOneK3SourceOfRoles
              ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
              ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
              ((MainTheorem.Eq30.residualCountEquiv data V).symm residual))
            third := by
    rw [Eq29.PaperFrequency.termOneK1SourceOfRoles_residual_irrel
      ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
      ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
      ({ Z := 0, B := 0, S := 0, X := 0 } :
        Eq29.PaperFrequency.TermOneResidual V
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.a7Rank data.source.delta1Count)
      ((MainTheorem.Eq30.residualCountEquiv data V).symm residual)]
    rw [Eq29.PaperFrequency.termOneK3SourceOfRoles_left_irrel
      ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
      ({ Q := 0, N := 0, P := 0, T := 0 } :
        Eq29.ClearedFrequency.TermOneLeft V
          data.source.a7Rank data.source.delta1Count
          data.source.sharedA2.n5 data.source.sharedA2.n6)
      ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
      ((MainTheorem.Eq30.residualCountEquiv data V).symm residual)]
  simp_rw [hforced]
  rw [← sum_termOnePrivateResidualPairCharacter_eq_shared_mul_orthogonality
    B hB]
  simp_rw [Finset.mul_sum]
  rw [← Equiv.sum_comp
    (MainTheorem.Eq30.leftCountEquiv data V).symm]
  apply Finset.sum_congr rfl
  intro left _
  rw [← Equiv.sum_comp
    (MainTheorem.Eq30.residualCountEquiv data V).symm]

/-- Summing the retained counted `(W,Y,D)` characters after the private and
residual role fold gives the complete eleven-role orthogonality product. -/
theorem MainTheorem.Eq30.sum_countedTermOneSharedCharacters_mul_privateSupport
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (first :
      Eq29.ClearedK1Index
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count → V)
    (third :
      Eq29.ClearedK3Index
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count → V)
    (weight : ℝ) :
    (∑ shared : Eq29.ClearedFrequency.TermOneShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right,
      weight *
        (hCharacter B
              ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared).W
              (fun i => first (eq29ClearedK1_Y1 i) +
                third (eq29ClearedK3_A1 i)) *
            hCharacter B
              ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared).Y
              (fun i => first (eq29ClearedK1_Y2 i) +
                third (eq29ClearedK3_A2 i)) *
          hCharacter B
            ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared).D
            (fun i => first (eq29ClearedK1_P0pp i) +
              third (eq29ClearedK3_PQ0pp i)) *
          termOnePrivateResidualOrthogonalityProduct first third)) =
      weight * termOneRoleOrthogonalityProduct first third := by
  rw [← MainTheorem.Eq30.sum_countedTermOneRolePairCharacter_mul
    data B hB first third weight]
  apply Finset.sum_congr rfl
  intro shared _
  symm
  rw [←
    MainTheorem.Eq30.sum_countedTermOnePrivateResidualPairCharacter_mul
      data B hB shared first third weight]
  apply Finset.sum_congr rfl
  intro left _
  apply Finset.sum_congr rfl
  intro residual _
  rw [Eq29.PaperFrequency.termOneK1SourceOfRoles_residual_irrel
    ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
    ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
    ({ Z := 0, B := 0, S := 0, X := 0 } :
      Eq29.PaperFrequency.TermOneResidual V
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.a7Rank data.source.delta1Count)
    ((MainTheorem.Eq30.residualCountEquiv data V).symm residual)]
  rw [Eq29.PaperFrequency.termOneK3SourceOfRoles_left_irrel
    ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
    ({ Q := 0, N := 0, P := 0, T := 0 } :
      Eq29.ClearedFrequency.TermOneLeft V
        data.source.a7Rank data.source.delta1Count
        data.source.sharedA2.n5 data.source.sharedA2.n6)
    ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
    ((MainTheorem.Eq30.residualCountEquiv data V).symm residual)]

/-- Coordinate covariance transports the complete K₁/K₃ character product
back to the eleven source roles. The semantic static blocks cancel within each assignment
pair. -/
theorem MainTheorem.Eq30.rawTermOneRolePairCharacter_factor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4,
        (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.a7ComplementCount)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.source.a7Rank data.source.delta1Count
      data.source.sharedA2.n5 data.source.sharedA2.n6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.a7Rank data.source.delta1Count)
    (firstStatic thirdStatic :
      data.source.simultaneousStaticIndex A → V)
    (firstLive₁ firstLive₂ thirdLive₁ thirdLive₂ :
      data.source.simultaneousLiveIndex → V) :
    hCharacter B
          (MainTheorem.Eq30.semanticToRawFrequency data hnormal
            (Sum.elim 0
              (dualFrequencyAction (Basis26.FirstRow.k1Map data)
                (Eq29.PaperFrequency.termOneK1SourceOfRoles
                  shared left
                  ({ Z := 0, B := 0, S := 0, X := 0 } :
                    Eq29.PaperFrequency.TermOneResidual V
                      data.source.sharedA2.n3 data.source.sharedA2.n4
                      data.source.a7Rank data.source.delta1Count)))))
          (MainTheorem.Eq30.semanticRawSplitPairReassembly
            data hnormal firstStatic firstLive₁ firstLive₂) *
        hCharacter B
          (MainTheorem.Eq30.semanticToRawFrequency data hnormal
            (Sum.elim 0
              (dualFrequencyAction (Basis26.ThirdRow.k3Map data)
                (Eq29.PaperFrequency.termOneK3SourceOfRoles
                  shared
                  ({ Q := 0, N := 0, P := 0, T := 0 } :
                    Eq29.ClearedFrequency.TermOneLeft V
                      data.source.a7Rank data.source.delta1Count
                      data.source.sharedA2.n5 data.source.sharedA2.n6)
                  residual))))
          (MainTheorem.Eq30.semanticRawSplitPairReassembly
            data hnormal thirdStatic thirdLive₁ thirdLive₂) =
      hCharacter B shared.W
          (fun i =>
            tupleLinearMapAction (Basis26.FirstRow.k1Map data)
                (firstLive₁ + firstLive₂) (eq29ClearedK1_Y1 i) +
              tupleLinearMapAction (Basis26.ThirdRow.k3Map data)
                (thirdLive₁ + thirdLive₂) (eq29ClearedK3_A1 i)) *
        hCharacter B shared.Y
          (fun i =>
            tupleLinearMapAction (Basis26.FirstRow.k1Map data)
                (firstLive₁ + firstLive₂) (eq29ClearedK1_Y2 i) +
              tupleLinearMapAction (Basis26.ThirdRow.k3Map data)
                (thirdLive₁ + thirdLive₂) (eq29ClearedK3_A2 i)) *
        hCharacter B shared.D
          (fun i =>
            tupleLinearMapAction (Basis26.FirstRow.k1Map data)
                (firstLive₁ + firstLive₂) (eq29ClearedK1_P0pp i) +
              tupleLinearMapAction (Basis26.ThirdRow.k3Map data)
                (thirdLive₁ + thirdLive₂) (eq29ClearedK3_PQ0pp i)) *
        hCharacter B left.Q
          (fun i => tupleLinearMapAction (Basis26.FirstRow.k1Map data)
            (firstLive₁ + firstLive₂) (eq29ClearedK1_P0 i)) *
        hCharacter B left.N
          (fun i => tupleLinearMapAction (Basis26.FirstRow.k1Map data)
            (firstLive₁ + firstLive₂) (eq29ClearedK1_P1 i)) *
        hCharacter B left.P
          (fun i => tupleLinearMapAction (Basis26.FirstRow.k1Map data)
            (firstLive₁ + firstLive₂) (eq29ClearedK1_Y5 i)) *
        hCharacter B left.T
          (fun i => tupleLinearMapAction (Basis26.FirstRow.k1Map data)
            (firstLive₁ + firstLive₂) (eq29ClearedK1_Y6 i)) *
        hCharacter B residual.Z
          (fun i => tupleLinearMapAction
            (Basis26.ThirdRow.k3Map data)
            (thirdLive₁ + thirdLive₂) (eq29ClearedK3_A3 i)) *
        hCharacter B residual.B
          (fun i => tupleLinearMapAction
            (Basis26.ThirdRow.k3Map data)
            (thirdLive₁ + thirdLive₂) (eq29ClearedK3_A4 i)) *
        hCharacter B residual.S
          (fun i => tupleLinearMapAction
            (Basis26.ThirdRow.k3Map data)
            (thirdLive₁ + thirdLive₂) (eq29ClearedK3_PQ0 i)) *
        hCharacter B residual.X
          (fun i => tupleLinearMapAction
            (Basis26.ThirdRow.k3Map data)
            (thirdLive₁ + thirdLive₂) (eq29ClearedK3_PQ1 i)) := by
  rw [← MainTheorem.Eq30.semanticRawFullPairAssignment_eq_rawPairSum
    data hnormal firstStatic firstLive₁ firstLive₂]
  rw [← MainTheorem.Eq30.semanticRawFullPairAssignment_eq_rawPairSum
    data hnormal thirdStatic thirdLive₁ thirdLive₂]
  rw [← MainTheorem.Eq30.semanticLivePairCharacter_eq_rawFullPairCharacter]
  rw [← MainTheorem.Eq30.semanticLivePairCharacter_eq_rawFullPairCharacter]
  rw [← hCharacter_tupleLinearMapAction]
  rw [← hCharacter_tupleLinearMapAction]
  rw [Eq29.PaperFrequency.termOneK1SourceOfRoles_residual_irrel
    shared left
    ({ Z := 0, B := 0, S := 0, X := 0 } :
      Eq29.PaperFrequency.TermOneResidual V
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.a7Rank data.source.delta1Count)
    residual]
  rw [Eq29.PaperFrequency.termOneK3SourceOfRoles_left_irrel
    shared
    ({ Q := 0, N := 0, P := 0, T := 0 } :
      Eq29.ClearedFrequency.TermOneLeft V
        data.source.a7Rank data.source.delta1Count
        data.source.sharedA2.n5 data.source.sharedA2.n6)
    left residual]
  exact termOneRolePairCharacter_factor B shared left residual
    (tupleLinearMapAction (Basis26.FirstRow.k1Map data)
      (firstLive₁ + firstLive₂))
    (tupleLinearMapAction (Basis26.ThirdRow.k3Map data)
      (thirdLive₁ + thirdLive₂))

end Grassmann.Pseudorandom
