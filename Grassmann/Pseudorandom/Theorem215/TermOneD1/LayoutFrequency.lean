import Grassmann.Pseudorandom.Theorem215.Reindexing.CompanionBlockFold

/-!
# Rank-layout frequencies for the D1 case of Term₁

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), D1 case of Term₁. A rank layout is a tuple
`((prefix, Qt), (shared, left))` (`termOneD1LayoutIndex`); `termOneD1LayoutFrequency` turns it
into a frequency `Fin idx.1 → V`, and `termOneD1LayoutEquiv` shows that this is a bijection onto
all such frequencies.

The file also defines translations of the shared and private-left role blocks, the index types
of first/third pairs `(T₁, T₃)` and companion pairs `(T₂, T₄)`, the first/third coefficient
product, and the tail-diagonal indicator. It proves that `termOneCorrectedFirstFactor` is the
signed first/third pair sum over the tail diagonal, and the weighted-average forms of this
identity used in Lemma 7.2.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Fourier.NormalForm in
/-- The Fourier frequency `Fin idx.1 → V` represented by a Term₁ D1 rank layout. -/
def termOneD1LayoutFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (x : termOneD1LayoutIndex data V) : Fin idx.1 → V :=
  termOneRankLayoutFrequency data x.1.1 x.1.2 x.2.1 x.2.2

open Fourier.NormalForm in
/-- The rank layout `(prefix, Qt, shared, left)` is in bijection with all frequencies of
length `idx.1`, via `termOneD1LayoutFrequency`. -/
noncomputable def termOneD1LayoutEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V]
    (data : Basis26.NormalForm A) :
    termOneD1LayoutIndex data V ≃ (Fin idx.1 → V) := by
  refine Equiv.ofBijective (termOneD1LayoutFrequency data) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    rcases x with ⟨⟨pref, Qt⟩, ⟨shared, left⟩⟩
    rcases y with ⟨⟨pref', Qt'⟩, ⟨shared', left'⟩⟩
    have hparts :=
      (termOneRankLayoutFrequency_eq_iff data pref pref' Qt Qt'
        shared shared' left left').mp hxy
    rcases hparts with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  · let s := termOneD1PrefixLength data
    let t := data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar
    let p := data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
      data.HN.carriers.d0Right
    let q := data.HN.carriers.psi7a + data.HN.carriers.delta1 +
      data.HN.carriers.phi5 + data.HN.carriers.phi6
    let ePrefixTail :
        ((Fin s → V) × (Fin t → V)) ≃ (Fin (s + t) → V) :=
      Fin.appendEquiv s t
    let eRoles :
        (Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right ×
          Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
            data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) ≃
          (Fin (p + q) → V) :=
      termOneD1RoleTailEquiv data
    let eBlocks := Equiv.prodCongr ePrefixTail eRoles
    let eAppend :
        ((Fin (s + t) → V) × (Fin (p + q) → V)) ≃
          (Fin ((s + t) + (p + q)) → V) :=
      Fin.appendEquiv (s + t) (p + q)
    have hcast : (s + t) + (p + q) = idx.1 := by
      have hlayout := termOnePrefixRankLayout_data data
      calc
        (s + t) + (p + q) = s + (t + (p + q)) := Nat.add_assoc s t (p + q)
        _ = idx.1 := by simpa [s, t, p, q] using hlayout
    let eCast : (Fin ((s + t) + (p + q)) → V) ≃ (Fin idx.1 → V) :=
      finTupleCastEquiv hcast
    exact Fintype.card_congr (eBlocks.trans (eAppend.trans eCast))

@[simp] theorem termOneD1LayoutEquiv_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V]
    (data : Basis26.NormalForm A)
    (x : termOneD1LayoutIndex data V) :
    termOneD1LayoutEquiv data x = termOneD1LayoutFrequency data x := by
  rfl

open Fourier.NormalForm in
/-- The first `termOneD1PrefixStaticTailLength` coordinates of a Term₁ rank-layout frequency
are the appended tuple `Fin.append pref Qt`. -/
theorem termOneD1LayoutFrequency_prefixStaticTail
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (pref : Fin (termOneD1PrefixLength data) → V)
    (Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (j : Fin (termOneD1PrefixStaticTailLength data)) :
    termOneD1LayoutFrequency data ((pref, Qt), shared, left)
        (Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data)
          (Fin.castAdd _ j)) =
      Fin.append pref Qt j := by
  let roles := Fin.append (termOneSharedTail shared) (termOneLeftTail left)
  have hassoc := congr_fun (Fin.append_assoc pref Qt roles)
    (Fin.castAdd _ j)
  unfold termOneD1LayoutFrequency termOneRankLayoutFrequency
  rw [finTupleCast_apply]
  calc
    _ = (Fin.append pref (Fin.append Qt roles) ∘
          Fin.cast (Nat.add_assoc _ _ _)) (Fin.castAdd _ j) := by
        apply congrArg (Fin.append pref (Fin.append Qt roles))
        apply Fin.ext
        rfl
    _ = Fin.append (Fin.append pref Qt) roles (Fin.castAdd _ j) := hassoc.symm
    _ = Fin.append pref Qt j := Fin.append_left _ _ j

/-- Appending two coordinate blocks preserves pointwise addition. -/
theorem finAppend_add {m n : ℕ} {V : Type v} [Add V]
    (a c : Fin m → V) (b d : Fin n → V) :
    (fun i => Fin.append a b i + Fin.append c d i) =
      Fin.append (fun i => a i + c i) (fun i => b i + d i) := by
  funext i
  exact Fin.addCases (fun j => by simp [Fin.append])
    (fun j => by simp [Fin.append]) i

/-- Recasting a tuple along a length equality preserves pointwise addition. -/
theorem finTupleCast_add {m n : ℕ} {V : Type v} [Add V]
    (h : m = n) (a b : Fin m → V) :
    (fun i => finTupleCast h a i + finTupleCast h b i) =
      finTupleCast h (fun i => a i + b i) := by
  funext i
  rfl

open Fourier.NormalForm in
/-- Coordinatewise translation on the Lemma 7.2 shared role block. -/
def termOneD1SharedAdd
    {V : Type v} [Add V] {sigma1 sigma2 d0Right : ℕ}
    (x y : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right) :
    Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right where
  W i := x.W i + y.W i
  Y i := x.Y i + y.Y i
  D i := x.D i + y.D i

open Fourier.NormalForm in
/-- Coordinatewise translation on the Lemma 7.2 private-left role block. -/
def termOneD1LeftAdd
    {V : Type v} [Add V] {psi7a delta1 phi5 phi6 : ℕ}
    (x y :
      Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6) :
    Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 where
  Q i := x.Q i + y.Q i
  N i := x.N i + y.N i
  P i := x.P i + y.P i
  T i := x.T i + y.T i

open Boolean
/-- Translation by a fixed shared role, as a permutation (over an `F2`-module it is its own
inverse). -/
def termOneD1SharedAddEquiv
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 d0Right : ℕ}
    (x : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right) :
    Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ≃
      Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right where
  toFun := termOneD1SharedAdd x
  invFun := termOneD1SharedAdd x
  left_inv y := by
    cases x with
    | mk W Y D =>
      cases y with
      | mk W' Y' D' =>
        simp only [termOneD1SharedAdd]
        congr 1 <;> funext i <;>
          rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
  right_inv y := by
    cases x with
    | mk W Y D =>
      cases y with
      | mk W' Y' D' =>
        simp only [termOneD1SharedAdd]
        congr 1 <;> funext i <;>
          rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]

open Boolean
/-- Translation by a fixed private-left role, as a permutation (its own inverse). -/
def termOneD1LeftAddEquiv
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {psi7a delta1 phi5 phi6 : ℕ}
    (x : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6) :
    Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ≃
      Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 where
  toFun := termOneD1LeftAdd x
  invFun := termOneD1LeftAdd x
  left_inv y := by
    cases x with
    | mk Q N P T =>
      cases y with
      | mk Q' N' P' T' =>
        simp only [termOneD1LeftAdd]
        congr 1 <;> funext i <;>
          rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
  right_inv y := by
    cases x with
    | mk Q N P T =>
      cases y with
      | mk Q' N' P' T' =>
        simp only [termOneD1LeftAdd]
        congr 1 <;> funext i <;>
          rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]

open Fourier.NormalForm in
/-- A D1 first/third pair `(T₁, T₃)`, each given by its Term₁ rank layout. -/
abbrev termOneD1FirstPairIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) : Type v :=
  termOneD1LayoutIndex data V × termOneD1LayoutIndex data V

/-- A D1 companion pair `(T₂,T₄)`. -/
abbrev termOneD1CompanionPairIndex (idx : Fin (l + 1)) (V : Type v) : Type v :=
  (Fin idx.1 → V) × (Fin idx.1 → V)

open Boolean
/-- The product `f̂(T₁) f̂(T₃)` of zoom-table Fourier coefficients for a first/third pair. -/
def termOneD1FirstPairCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (x : termOneD1FirstPairIndex data V) : ℝ :=
  fourierCoeff B (theorem213ZoomLevelTable F idx) (termOneD1LayoutFrequency data x.1) *
    fourierCoeff B (theorem213ZoomLevelTable F idx) (termOneD1LayoutFrequency data x.2)

open Fourier.NormalForm in
/--
The tail-diagonal predicate on a first/third pair for a fixed shared `(W,Y,D)` block: the two
rank layouts have the same static tail `Qt` and the same private-left block, and both shared
blocks equal `shared`.
-/
def termOneD1FirstPairTailDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (x : termOneD1FirstPairIndex data V) : Prop :=
  x.1.1.2 = x.2.1.2 ∧ x.1.2.1 = shared ∧ x.2.2.1 = shared ∧ x.1.2.2 = x.2.2.2

open Fourier.NormalForm in
/-- Real-valued indicator of `termOneD1FirstPairTailDiagonal`. -/
noncomputable def termOneD1FirstPairTailDiagonalIndicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (x : termOneD1FirstPairIndex data V) : ℝ := by
  classical
  exact
    (if x.1.1.2 = x.2.1.2 then (1 : ℝ) else 0) *
      (if x.1.2.1 = shared then (1 : ℝ) else 0) *
        (if x.2.2.1 = shared then (1 : ℝ) else 0) *
          (if x.1.2.2 = x.2.2.2 then (1 : ℝ) else 0)

/--
Summing the products `c p₁ q s l * c p₂ q s l` over `q`, `l`, `p₁`, `p₂` at a fixed `s = shared`
equals the full eightfold sum of `c p₁ q₁ s₁ l₁ * c p₂ q₂ s₂ l₂` restricted to the diagonal
`q₁ = q₂`, `s₁ = s₂ = shared`, `l₁ = l₂`.
-/
theorem sum_tailDiagonal_pair_eq
    {P Q S L : Type*} [Fintype P] [Fintype Q] [Fintype S] [Fintype L]
    [DecidableEq Q] [DecidableEq S] [DecidableEq L]
    (shared : S) (c : P → Q → S → L → ℝ) :
    (∑ q : Q, ∑ left : L, ∑ p₁ : P, ∑ p₂ : P,
        c p₁ q shared left * c p₂ q shared left) =
      ∑ p₁ : P, ∑ q₁ : Q, ∑ s₁ : S, ∑ l₁ : L,
        ∑ p₂ : P, ∑ q₂ : Q, ∑ s₂ : S, ∑ l₂ : L,
          c p₁ q₁ s₁ l₁ * c p₂ q₂ s₂ l₂ *
            ((if q₁ = q₂ then (1 : ℝ) else 0) *
              (if s₁ = shared then (1 : ℝ) else 0) *
                (if s₂ = shared then (1 : ℝ) else 0) *
                  (if l₁ = l₂ then (1 : ℝ) else 0)) := by
  classical
  simp [mul_comm]
  calc
    (∑ q : Q, ∑ left : L, ∑ p₁ : P, ∑ p₂ : P,
        c p₁ q shared left * c p₂ q shared left)
        =
      ∑ q : Q, ∑ p₁ : P, ∑ left : L, ∑ p₂ : P,
        c p₁ q shared left * c p₂ q shared left := by
          apply Finset.sum_congr rfl
          intro q _
          rw [Finset.sum_comm]
    _ =
      ∑ p₁ : P, ∑ q : Q, ∑ left : L, ∑ p₂ : P,
        c p₁ q shared left * c p₂ q shared left := by
          rw [Finset.sum_comm]

open Boolean
/--
`termOneCorrectedFirstFactor` at a shared block is the signed sum over first/third pairs `x` of
`termOneD1FirstPairCoeff x` times the tail-diagonal indicator: the square expansion of the M₁
side of Lemma 7.2.
-/
theorem termOneCorrectedFirstFactor_eq_firstPairTailDiagonalSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) :
    termOneCorrectedFirstFactor data B F shared =
      ∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          termOneD1FirstPairTailDiagonalIndicator data shared x := by
  classical
  rw [termOneCorrectedFirstFactor_eq_prefixPairSum]
  let coeff :
      (Fin (idx.1 -
          ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V) →
        (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar) → V) →
        Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right →
        Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
          data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6 →
        ℝ :=
    fun pref Qt shared left =>
      fourierCoeff B (theorem213ZoomLevelTable F idx)
        (termOneRankLayoutFrequency data pref Qt shared left)
  change (∑ Qt, ∑ left, ∑ pref₁, ∑ pref₂,
      coeff pref₁ Qt shared left * coeff pref₂ Qt shared left) =
    ∑ x : termOneD1FirstPairIndex data V,
      termOneD1FirstPairCoeff data B F x *
        termOneD1FirstPairTailDiagonalIndicator data shared x
  rw [sum_tailDiagonal_pair_eq shared coeff]
  unfold termOneD1FirstPairIndex termOneD1LayoutIndex termOneD1FirstPairCoeff
    termOneD1LayoutFrequency termOneD1FirstPairTailDiagonalIndicator
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p₁ _
  apply Finset.sum_congr rfl
  intro q₁ _
  apply Finset.sum_congr rfl
  intro s₁ _
  apply Finset.sum_congr rfl
  intro l₁ _
  apply Finset.sum_congr rfl
  intro p₂ _
  apply Finset.sum_congr rfl
  intro q₂ _
  apply Finset.sum_congr rfl
  intro s₂ _
  apply Finset.sum_congr rfl
  intro l₂ _
  simp [coeff]

open Boolean
/--
For every weight `phi` on shared blocks, the average over shared blocks of
`termOneCorrectedFirstFactor * phi` equals the sum over first/third pairs `x` of
`termOneD1FirstPairCoeff x` times the average of the tail-diagonal indicator of `x` times `phi`.
-/
theorem termOneCorrectedFirstFactor_weightedAvg_eq_firstPairTailDiagonalWeightedSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (phi :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right → ℝ) :
    Probability.avg
        (fun shared :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right =>
          termOneCorrectedFirstFactor data B F shared * phi shared) =
      ∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          Probability.avg
            (fun shared :
                Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
                  data.HN.carriers.sigma2 data.HN.carriers.d0Right =>
              termOneD1FirstPairTailDiagonalIndicator data shared x * phi shared) := by
  classical
  let Shared :=
    Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right
  calc
    Probability.avg
        (fun shared : Shared =>
          termOneCorrectedFirstFactor data B F shared * phi shared)
        =
      Probability.avg
        (fun shared : Shared =>
          (∑ x : termOneD1FirstPairIndex data V,
            termOneD1FirstPairCoeff data B F x *
              termOneD1FirstPairTailDiagonalIndicator data shared x) * phi shared) := by
          apply Probability.avg_eq_of_const
          intro shared
          rw [termOneCorrectedFirstFactor_eq_firstPairTailDiagonalSum]
    _ =
      Probability.avg
        (fun shared : Shared =>
          ∑ x : termOneD1FirstPairIndex data V,
            (termOneD1FirstPairCoeff data B F x *
              termOneD1FirstPairTailDiagonalIndicator data shared x) * phi shared) := by
          apply Probability.avg_eq_of_const
          intro shared
          rw [Finset.sum_mul]
    _ =
      ∑ x : termOneD1FirstPairIndex data V,
        Probability.avg
          (fun shared : Shared =>
            (termOneD1FirstPairCoeff data B F x *
              termOneD1FirstPairTailDiagonalIndicator data shared x) * phi shared) := by
          rw [Probability.avg_sum_comm]
    _ =
      ∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          Probability.avg
            (fun shared : Shared =>
              termOneD1FirstPairTailDiagonalIndicator data shared x * phi shared) := by
          apply Finset.sum_congr rfl
          intro x _
          calc
            Probability.avg
                (fun shared : Shared =>
                  (termOneD1FirstPairCoeff data B F x *
                    termOneD1FirstPairTailDiagonalIndicator data shared x) * phi shared)
                =
              Probability.avg
                (fun shared : Shared =>
                  termOneD1FirstPairCoeff data B F x *
                    (termOneD1FirstPairTailDiagonalIndicator data shared x * phi shared)) := by
                  apply Probability.avg_eq_of_const
                  intro shared
                  ring
            _ =
              termOneD1FirstPairCoeff data B F x *
                Probability.avg
                  (fun shared : Shared =>
                    termOneD1FirstPairTailDiagonalIndicator data shared x * phi shared) := by
                  rw [Probability.avg_mul_left]

open Boolean
/--
For every function `psi` of a shared block and an element of a finite nonempty type `Right`, the
average over shared blocks of `termOneCorrectedFirstFactor` times the average of `psi` equals the
sum over first/third pairs `x` of `termOneD1FirstPairCoeff x` times the joint average over
`(shared, right)` of the tail-diagonal indicator of `x` times `psi`.
-/
theorem termOneCorrectedFirstFactor_sharedRightAvg_eq_firstPairTailDiagonalRightWeightedSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    {Right : Type v} [Fintype Right] [Nonempty Right]
    (psi :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right → Right → ℝ) :
    Probability.avg
        (fun shared :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right =>
          termOneCorrectedFirstFactor data B F shared * Probability.avg (psi shared)) =
      ∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          Probability.avg
            (fun sr :
                Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
                  data.HN.carriers.sigma2 data.HN.carriers.d0Right × Right =>
              termOneD1FirstPairTailDiagonalIndicator data sr.1 x * psi sr.1 sr.2) := by
  classical
  let Shared :=
    Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right
  rw [termOneCorrectedFirstFactor_weightedAvg_eq_firstPairTailDiagonalWeightedSum
    (data := data) (B := B) (F := F) (phi := fun shared : Shared => Probability.avg (psi shared))]
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg (fun r : ℝ => termOneD1FirstPairCoeff data B F x * r)
  calc
    Probability.avg
        (fun shared : Shared =>
          termOneD1FirstPairTailDiagonalIndicator data shared x * Probability.avg (psi shared))
        =
      Probability.avg
        (fun shared : Shared =>
          Probability.avg
            (fun right : Right =>
              termOneD1FirstPairTailDiagonalIndicator data shared x * psi shared right)) := by
          apply Probability.avg_eq_of_const
          intro shared
          rw [Probability.avg_mul_left]
    _ =
      Probability.avg
        (fun sr : Shared × Right =>
          termOneD1FirstPairTailDiagonalIndicator data sr.1 x * psi sr.1 sr.2) := by
          exact (Probability.avg_prod_eq_avg_avg
            (f := fun shared (right : Right) =>
              termOneD1FirstPairTailDiagonalIndicator data shared x * psi shared right)).symm


end Grassmann.Pseudorandom
