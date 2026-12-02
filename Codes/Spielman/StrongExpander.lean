import PCP.DinurReingold.Codes.Assembly

set_option maxRecDepth 100000

/-!
# A stronger fiber-power expander for Spielman's Theorem 19

The fiber-power expander with `t = 19` in `PCP.DinurReingold.Codes.Assembly` has normalized
spectral bound `0.096`.  That is enough for a local code of rate `> 1/2`, but not for
Theorem 19 of Spielman, *Linear-time encodable and decodable error-correcting codes*, which
needs a local code of rate greater than `4/5`.  This file runs the same
finite-field fiber-power construction with the odd power `t = 101`: the permutation presentation
of the Margulis–Gabber–Galil (MGG) expander is lifted by words of length `t`, and multiplicative
cosets in the unit group of a finite field of characteristic `3` provide the labels.  The result is
a family of `strongFiberDegree`-regular expanders with normalized spectral bound `1 / 100000` at a
dense set of vertex counts (`denseSizes_strongExpanderGraphAt`).

The file also constructs, by a Gilbert–Varshamov count, the binary local code used on each vertex
neighborhood (`exists_strongGeneratorCode`): `1024 * n = strongFiberDegree` message bits,
`256 * n - 1` check bits, and minimum distance at least `n + 1`.
-/

namespace Codes.Spielman

open PCP
open PCP.DinurReingold
open PCP.DinurReingold.CodeAssembly
open PCP.DinurReingold.MGGLift
open PCP.DinurReingold.FiberSeparatedPower
open PCP.DinurReingold.FiberSpectralAssembly
open scoped BigOperators
open scoped Matrix

noncomputable section

local instance instDecidableEqOrientedEdges {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] : DecidableEq (OrientedEdges G) :=
  Subtype.instDecidableEq

/-! ## The longer field power -/

/-- The word length `t = 101` of the fiber-power construction. -/
def strongFiberT : ℕ := 101

/-- The finite field of the fiber-power construction at `t = strongFiberT`; its cardinality is
`3 ^ (2 ^ 301)` (`strongFiberQ_def`). -/
abbrev StrongFiber : Type := FiberNegPartition.Fib strongFiberT

/-- The number `8 ^ t` of words of length `t` over the 8 MGG generators; it is also the number of
cosets used as labels. -/
def strongFiberK : ℕ := 8 ^ strongFiberT

/-- The field-power exponent `2 ^ 301`, sealed **together with its defining equation**.

`opaque` stops the *kernel* from ever evaluating the numeral, which `irreducible` does not (that
is only an elaboration hint, and proofs such as `strongFiberK_sq_le_card` then fail with "the
kernel refused to evaluate `Nat.pow`").  Sealing the bare `ℕ` would leave its defining equation
provable only by `native_decide`, which the compiler can evaluate but the kernel cannot, so it
would add an `ofReduceBool` axiom to every result that uses it.

Sealing a **subtype** gives both: the value is still opaque to the kernel, and the equation travels
with it as `.2`. -/
opaque strongFiberExpAux : {n : ℕ // n = 2 ^ (3 * strongFiberT - 2)} :=
  ⟨2 ^ (3 * strongFiberT - 2), rfl⟩

/-- The field-power exponent `2 ^ 301`, read off the sealed `strongFiberExpAux`. -/
def strongFiberExp : ℕ := strongFiberExpAux.1

/-- The field size, represented by the finite-field cardinality so that elaboration does
not try to evaluate the numeral `3 ^ (2 ^ 301)`. -/
def strongFiberQ : ℕ := Fintype.card StrongFiber

attribute [irreducible] strongFiberT strongFiberQ

theorem strongFiberExp_eq : strongFiberExp = 2 ^ (3 * strongFiberT - 2) :=
  strongFiberExpAux.2

theorem strongGaloisExp : FiberNegPartition.galoisExp strongFiberT = strongFiberExp :=
  strongFiberExp_eq.symm

theorem strongFiberQ_def : strongFiberQ = 3 ^ strongFiberExp := by
  calc
    strongFiberQ = Fintype.card StrongFiber := by
      unfold strongFiberQ
      rfl
    _ = 3 ^ FiberNegPartition.galoisExp strongFiberT :=
      FiberNegPartition.card_Fib strongFiberT
    _ = 3 ^ strongFiberExp := congrArg (fun e : ℕ => 3 ^ e) strongGaloisExp

theorem strongFiberT_odd : Odd strongFiberT := by
  refine ⟨50, ?_⟩
  norm_num [strongFiberT]

theorem card_StrongFiber : Fintype.card StrongFiber = strongFiberQ := by
  unfold strongFiberQ
  rfl

theorem strongFiberQ_pos : 0 < strongFiberQ := by
  rw [strongFiberQ_def]
  positivity

theorem strongFiberK_pos : 0 < strongFiberK := by
  unfold strongFiberK
  positivity

theorem strongFiberK_eq_two_pow : strongFiberK = 2 ^ (3 * strongFiberT) := by
  unfold strongFiberK
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]

theorem strongFieldCard_valuation (t : ℕ) (ht : 1 ≤ t) :
    ∃ q : ℕ, Fintype.card (FiberNegPartition.Fib t) = q ∧
      (2 ^ (3 * t) ∣ q - 1) ∧ Odd ((q - 1) / 2 ^ (3 * t)) := by
  obtain ⟨q, -, hq, hdvd, hodd⟩ :=
    FiberFieldChoice.exists_field_with_valuation t ht
  have hcard : Fintype.card (FiberNegPartition.Fib t) = q := by
    rw [FiberNegPartition.card_Fib]
    exact hq.symm ▸ rfl
  exact ⟨q, hcard, hdvd, hodd⟩

set_option maxRecDepth 100000 in
theorem strongFiberQ_valuation :
    strongFiberK ∣ strongFiberQ - 1 ∧ Odd ((strongFiberQ - 1) / strongFiberK) := by
  obtain ⟨q, hcard, hdvd, hodd⟩ :=
    strongFieldCard_valuation strongFiberT (by norm_num [strongFiberT])
  have hke : (2 : ℕ) ^ (3 * strongFiberT) = strongFiberK :=
    strongFiberK_eq_two_pow.symm
  rw [← card_StrongFiber, hcard]
  rw [hke] at hdvd hodd
  exact ⟨hdvd, hodd⟩

/-- The degree of the strong expander, `|StrongFiber| - 1`. -/
def strongFiberDegree : ℕ := Fintype.card StrongFiber - 1

/-- The size `strongFiberDegree / strongFiberK` of each label set: a coset of the index-`8 ^ t`
subgroup of the field units. -/
def strongFiberD : ℕ := strongFiberDegree / strongFiberK

theorem strongFiberDegree_eq :
    strongFiberDegree = Fintype.card StrongFiber - 1 := rfl

theorem strongFiberD_eq :
    strongFiberD = (Fintype.card StrongFiber - 1) / strongFiberK := rfl

theorem strongFiberDegree_eq_numeral : strongFiberDegree = strongFiberQ - 1 := by
  rw [strongFiberDegree_eq, card_StrongFiber]

theorem strongFiberK_dvd_degree : strongFiberK ∣ strongFiberDegree := by
  rw [strongFiberDegree_eq, card_StrongFiber]
  exact strongFiberQ_valuation.1

theorem strongFiberD_odd : Odd strongFiberD := by
  rw [strongFiberD_eq, card_StrongFiber]
  exact strongFiberQ_valuation.2

theorem strongFiberK_mul_D : strongFiberK * strongFiberD = strongFiberDegree :=
  Nat.mul_div_cancel' strongFiberK_dvd_degree

/-! ## The coset labelling and its quantitative estimates -/

/-- The partition of the field units into the cosets of the subgroup of index `strongFiberK`, used
as the label sets of the fiber power. -/
noncomputable def strongNegPartition :
    NegPartition StrongFiber (FiberNegPartition.CosetType (F := StrongFiber) strongFiberD) :=
  FiberNegPartition.cosetNegPartition strongFiberD strongFiberD_odd
    (FiberNegPartition.neg_one_ne_one_Fib strongFiberT)

open scoped Classical in
theorem card_strongCosetType :
    Fintype.card (FiberNegPartition.CosetType (F := StrongFiber) strongFiberD) = strongFiberK := by
  have hdvd : strongFiberK ∣ Fintype.card StrongFiber - 1 := by
    rw [← strongFiberDegree_eq]
    exact strongFiberK_dvd_degree
  exact FiberNegPartition.card_cosetType strongFiberK_pos hdvd

theorem card_word_strong :
    Fintype.card (Word (Fin 8) strongFiberT) = strongFiberK := by
  show Fintype.card (Fin strongFiberT → Fin 8) = strongFiberK
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rfl

open scoped Classical in
theorem card_strongCosetPart
    (c : FiberNegPartition.CosetType (F := StrongFiber) strongFiberD) :
    (FiberNegPartition.cosetPart strongFiberD c).card = strongFiberD := by
  induction c using Quotient.inductionOn with
  | h a =>
    rw [FiberNegPartition.cosetPart_mk,
      Finset.card_image_of_injective _ Units.val_injective]
    have hdvd : strongFiberK ∣ Fintype.card StrongFiber - 1 := by
      rw [← strongFiberDegree_eq]
      exact strongFiberK_dvd_degree
    exact card_unitsCoset strongFiberK_pos hdvd a

/-- The bound `(1 + (K - 1) * √|F|) / K`, with `K = strongFiberK`, on the norm of a nontrivial
additive character summed over one coset label (`norm_sum_strongCosetPart`). -/
noncomputable def strongBoundConst : ℝ :=
  (1 + ((strongFiberK : ℝ) - 1) * Real.sqrt (Fintype.card StrongFiber)) /
    (strongFiberK : ℝ)

open scoped Classical in
theorem norm_sum_strongCosetPart
    (c : FiberNegPartition.CosetType (F := StrongFiber) strongFiberD)
    {ψ : AddChar StrongFiber ℂ} (hψ : ψ ≠ 1) :
    ‖∑ h ∈ FiberNegPartition.cosetPart strongFiberD c, ψ h‖ ≤ strongBoundConst := by
  induction c using Quotient.inductionOn with
  | h a =>
    have hdvd : strongFiberK ∣ Fintype.card StrongFiber - 1 := by
      rw [← strongFiberDegree_eq]
      exact strongFiberK_dvd_degree
    have hbase := norm_sum_unitsCoset_le (F := StrongFiber) strongFiberK_pos hdvd a hψ
    rw [FiberNegPartition.cosetPart_mk,
      Finset.sum_image (fun x _ y _ hxy => Units.ext hxy)]
    exact hbase

open scoped Classical in
theorem exists_strongFiberLabel (m : ℕ) :
    ∃ L : FiberLabel StrongFiber (Word (Fin 8) strongFiberT)
        (wordInv (mggPP m)),
      (∀ w : Word (Fin 8) strongFiberT, (L.C w).card = strongFiberD) ∧
      (∀ (ψ : AddChar StrongFiber ℂ) (w : Word (Fin 8) strongFiberT), ψ ≠ 1 →
        ‖FiberSpectralAssembly.eta L ψ w‖ ≤ strongBoundConst) := by
  obtain ⟨L, hL⟩ := exists_fiberLabel_mem (mggPP m) strongFiberT_odd strongNegPartition
    (by rw [card_word_strong, card_strongCosetType])
  refine ⟨L, fun w => ?_, fun ψ w hψ => ?_⟩
  · obtain ⟨c, hc⟩ := hL w
    rw [hc]
    exact card_strongCosetPart c
  · obtain ⟨c, hc⟩ := hL w
    show ‖∑ h ∈ L.C w, ψ h‖ ≤ strongBoundConst
    rw [hc]
    exact norm_sum_strongCosetPart c hψ

/-! ## The stronger normalized spectral bound -/

/-- The normalized spectral bound `1 / 100000` of the strong expanders. -/
def strongFiberTheta : ℝ := 1 / 100000

theorem strongFiberTheta_pos : 0 < strongFiberTheta := by
  norm_num [strongFiberTheta]

theorem strongFiberTheta_lt_one : strongFiberTheta < 1 := by
  norm_num [strongFiberTheta]

theorem mggTheta_pow_strong_le :
    mggTheta ^ strongFiberT ≤ strongFiberTheta := by
  have htheta : mggTheta < (89 : ℝ) / 100 := by
    have hsqrt : Real.sqrt 2 < (1424 : ℝ) / 1000 := by
      apply (Real.sqrt_lt' (by norm_num)).mpr
      norm_num
    unfold mggTheta
    nlinarith
  have hpow : mggTheta ^ strongFiberT < ((89 : ℝ) / 100) ^ 101 := by
    have hT : strongFiberT = 101 := by norm_num [strongFiberT]
    rw [hT]
    exact pow_lt_pow_left₀ htheta mggTheta_nonneg (by norm_num)
  have hnum : ((89 : ℝ) / 100) ^ 101 < (1 : ℝ) / 100000 := by
    norm_num
  exact le_of_lt (hpow.trans hnum)

theorem strongFiberK_sq_le_card :
    10 ^ 10 * strongFiberK ^ 2 ≤ Fintype.card StrongFiber := by
  rw [card_StrongFiber]
  have hK : strongFiberK ^ 2 = 2 ^ 606 := by
    rw [strongFiberK_eq_two_pow, ← pow_mul]
    have hexp : 3 * strongFiberT * 2 = 606 := by
      norm_num [strongFiberT]
    rw [hexp]
  rw [hK]
  have h1 : 10 ^ 10 * 2 ^ 606 ≤ 2 ^ 640 := by
    calc
      10 ^ 10 * 2 ^ 606 ≤ 2 ^ 34 * 2 ^ 606 :=
        Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ 640 := by rw [← pow_add]
  have hexp : 640 ≤ strongFiberExp := by
    rw [strongFiberExp_eq]
    calc
      640 ≤ 2 ^ 10 := by norm_num
      _ ≤ 2 ^ (3 * strongFiberT - 2) := by
        exact Nat.pow_le_pow_right (by norm_num) (by norm_num [strongFiberT])
  have h2 : (2 : ℕ) ^ 640 ≤ 2 ^ strongFiberExp := by
    gcongr
  have h3 : (2 : ℕ) ^ strongFiberExp ≤ 3 ^ strongFiberExp :=
    Nat.pow_le_pow_left (by norm_num) _
  exact le_trans h1 (le_trans h2 (by rw [strongFiberQ_def]; exact h3))

theorem strongFiberK_le_sqrt_card :
    100000 * (strongFiberK : ℝ) ≤ Real.sqrt (Fintype.card StrongFiber) := by
  have hnat := strongFiberK_sq_le_card
  have hR : (100000 * (strongFiberK : ℝ)) ^ 2 ≤ (Fintype.card StrongFiber : ℝ) := by
    have hcast : ((10 ^ 10 * strongFiberK ^ 2 : ℕ) : ℝ) ≤
        ((Fintype.card StrongFiber : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    nlinarith [hcast]
  have h0 : (0 : ℝ) ≤ 100000 * (strongFiberK : ℝ) := by positivity
  calc
    100000 * (strongFiberK : ℝ) = Real.sqrt ((100000 * (strongFiberK : ℝ)) ^ 2) :=
      (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt (Fintype.card StrongFiber) := Real.sqrt_le_sqrt hR

theorem strongFiberK_mul_D_real :
    (strongFiberK : ℝ) * (strongFiberD : ℝ) =
      (Fintype.card StrongFiber : ℝ) - 1 := by
  have h := strongFiberK_mul_D
  have h1 : 1 ≤ Fintype.card StrongFiber := Fintype.card_pos
  have hcast : ((strongFiberK * strongFiberD : ℕ) : ℝ) =
      ((Fintype.card StrongFiber - 1 : ℕ) : ℝ) := by
    rw [h, strongFiberDegree_eq]
  rw [Nat.cast_sub h1] at hcast
  push_cast at hcast
  linarith

theorem strongFiberK_one_le : (1 : ℝ) ≤ (strongFiberK : ℝ) := by
  exact_mod_cast (show 1 ≤ strongFiberK from strongFiberK_pos)

theorem strongBoundConst_le :
    strongBoundConst ≤ strongFiberTheta * (strongFiberD : ℝ) := by
  have hKpos : (0 : ℝ) < (strongFiberK : ℝ) := by
    exact_mod_cast strongFiberK_pos
  set s : ℝ := Real.sqrt (Fintype.card StrongFiber) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = (Fintype.card StrongFiber : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hsK : 100000 * (strongFiberK : ℝ) ≤ s := strongFiberK_le_sqrt_card
  have hK1 : (1 : ℝ) ≤ (strongFiberK : ℝ) := strongFiberK_one_le
  have hs1 : (1 : ℝ) ≤ s := by nlinarith
  have hkey : 1 + ((strongFiberK : ℝ) - 1) * s ≤
      strongFiberTheta * ((strongFiberK : ℝ) * (strongFiberD : ℝ)) := by
    rw [strongFiberK_mul_D_real, ← hss]
    show 1 + ((strongFiberK : ℝ) - 1) * s ≤ (1 / 100000 : ℝ) * (s * s - 1)
    nlinarith [mul_le_mul_of_nonneg_right hsK hs0, hs1, hK1, hs0,
      mul_nonneg hs0 (sub_nonneg.mpr hsK)]
  rw [strongBoundConst, div_le_iff₀ hKpos]
  nlinarith [hkey]

theorem strongFiber_max_le :
    max ((strongFiberD : ℝ) * mggTheta ^ strongFiberT) strongBoundConst ≤
      strongFiberTheta * (strongFiberD : ℝ) := by
  refine max_le ?_ strongBoundConst_le
  have hd : (0 : ℝ) ≤ (strongFiberD : ℝ) := Nat.cast_nonneg _
  have hpow := mggTheta_pow_strong_le
  nlinarith [hpow, hd]

theorem cast_card_StrongFiber_sub_one :
    ((Fintype.card StrongFiber - 1 : ℕ) : ℝ) =
      (strongFiberK : ℝ) * (strongFiberD : ℝ) := by
  rw [Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card StrongFiber)]
  norm_num
  exact strongFiberK_mul_D_real.symm

/-! ## Adjacency and the spectral witness -/

theorem strongFiberGraphRegular_mulVec {m : ℕ} [NeZero m]
    (L : FiberLabel StrongFiber (Word (Fin 8) strongFiberT) (wordInv (mggPP m)))
    [DecidableRel (fiberGraph L).Adj] (f : LVtx m × StrongFiber → ℝ)
    (x : LVtx m × StrongFiber) :
    ((fiberGraphRegular L).toConstraintGraph.adjCountMatrix *ᵥ f) x =
      ∑ w : Word (Fin 8) strongFiberT, ∑ h ∈ L.C w,
        f (wordPerm (mggPP m) w x.1, x.2 + h) := by
  have hmul : ((fiberGraphRegular L).toConstraintGraph.adjCountMatrix *ᵥ f) x =
      ∑ y ∈ Finset.univ.filter (fun y => (fiberGraph L).Adj x y), f y :=
    mulVec_toRegularGraph (fiberGraph L) (card_neighbors L) f x
  rw [hmul, Finset.sum_sigma']
  refine (Finset.sum_bij (fun (p : (_ : Word (Fin 8) strongFiberT) × StrongFiber) _ =>
    ((wordPerm (mggPP m) p.1 x.1, x.2 + p.2) : LVtx m × StrongFiber)) ?_ ?_ ?_ ?_).symm
  · rintro ⟨w, h⟩ hp
    rw [Finset.mem_sigma] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w, h, hp.2, rfl⟩⟩
  · rintro ⟨w, h⟩ hp ⟨w', h'⟩ hp' heq
    rw [Finset.mem_sigma] at hp hp'
    obtain ⟨hw, hh⟩ := word_incr_injective L x hp.2 hp'.2 heq
    subst hw
    subst hh
    rfl
  · intro y hy
    obtain ⟨w, h, hh, rfl⟩ := (Finset.mem_filter.mp hy).2
    exact ⟨⟨w, h⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hh⟩, rfl⟩
  · rintro ⟨w, h⟩ _
    rfl

theorem strongFiberGraph_quadForm_bound {m : ℕ} [NeZero m]
    (L : FiberLabel StrongFiber (Word (Fin 8) strongFiberT) (wordInv (mggPP m)))
    [DecidableRel (fiberGraph L).Adj]
    (hCard : ∀ w : Word (Fin 8) strongFiberT, (L.C w).card = strongFiberD)
    (hEta : ∀ (ψ : AddChar StrongFiber ℂ) (w : Word (Fin 8) strongFiberT), ψ ≠ 1 →
      ‖FiberSpectralAssembly.eta L ψ w‖ ≤ strongBoundConst)
    (f : LVtx m × StrongFiber → ℝ) (hf : ∑ x : LVtx m × StrongFiber, f x = 0) :
    |∑ x : LVtx m × StrongFiber,
        f x * ((fiberGraphRegular L).toConstraintGraph.adjCountMatrix *ᵥ f) x|
      ≤ (strongFiberTheta * ((Fintype.card StrongFiber - 1 : ℕ) : ℝ)) *
        ∑ x : LVtx m × StrongFiber, f x ^ 2 := by
  classical
  set F : LVtx m × StrongFiber → ℂ := fun x => ((f x : ℝ) : ℂ) with hF
  have hFsum : ∑ x : LVtx m × StrongFiber, F x = 0 := by
    rw [hF]
    rw [← Complex.ofReal_sum, hf, Complex.ofReal_zero]
  have hfibAdj : ∀ x, FiberSpectralAssembly.fibAdj L F x =
      ((∑ w : Word (Fin 8) strongFiberT, ∑ h ∈ L.C w,
      f (wordPerm (mggPP m) w x.1, x.2 + h) : ℝ) : ℂ) := by
    intro x
    simp only [FiberSpectralAssembly.fibAdj, hF, Complex.ofReal_sum]
  have hinn : FiberSpectralAssembly.innF F (FiberSpectralAssembly.fibAdj L F) =
      ((∑ x : LVtx m × StrongFiber, f x *
        (∑ w : Word (Fin 8) strongFiberT, ∑ h ∈ L.C w,
          f (wordPerm (mggPP m) w x.1, x.2 + h)) : ℝ) : ℂ) := by
    simp only [FiberSpectralAssembly.innF, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hfibAdj x]
    simp [hF]
  have hnrm : FiberSpectralAssembly.nrm2F F =
      ∑ x : LVtx m × StrongFiber, f x ^ 2 := by
    simp only [FiberSpectralAssembly.nrm2F, hF, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hb := FiberSpectralAssembly.fiberGraph_spectral_bound (d := strongFiberD) L hCard
    (θG := mggTheta) (boundConst := strongBoundConst) mggTheta_nonneg
    (fun h hh => mggBaseOp_norm_le m h hh) hEta F hFsum
  rw [hinn, hnrm, Complex.norm_real, Real.norm_eq_abs] at hb
  have hrw : ∑ x : LVtx m × StrongFiber,
      f x * ((fiberGraphRegular L).toConstraintGraph.adjCountMatrix *ᵥ f) x =
      ∑ x : LVtx m × StrongFiber, f x *
        (∑ w : Word (Fin 8) strongFiberT, ∑ h ∈ L.C w,
          f (wordPerm (mggPP m) w x.1, x.2 + h)) :=
    Finset.sum_congr rfl fun x _ => by rw [strongFiberGraphRegular_mulVec L f x]
  rw [hrw]
  refine le_trans hb ?_
  have hsq : (0 : ℝ) ≤ ∑ x : LVtx m × StrongFiber, f x ^ 2 :=
    Finset.sum_nonneg fun x _ => sq_nonneg _
  have hKpos : (0 : ℝ) ≤ (strongFiberK : ℝ) := Nat.cast_nonneg _
  have hcoef : ((Fintype.card (Fin 8) : ℕ) : ℝ) ^ strongFiberT *
      max ((strongFiberD : ℝ) * mggTheta ^ strongFiberT) strongBoundConst ≤
      strongFiberTheta * ((Fintype.card StrongFiber - 1 : ℕ) : ℝ) := by
    rw [cast_card_StrongFiber_sub_one]
    have hmax := strongFiber_max_le
    have hcard : ((Fintype.card (Fin 8) : ℕ) : ℝ) ^ strongFiberT =
        (strongFiberK : ℝ) := by
      rw [Fintype.card_fin]
      change ((8 : ℕ) : ℝ) ^ strongFiberT = ((8 ^ strongFiberT : ℕ) : ℝ)
      push_cast
      rfl
    rw [hcard]
    nlinarith [hmax, hKpos]
  exact mul_le_mul_of_nonneg_right hcoef hsq

theorem two_le_card_StrongFiber : 2 ≤ Fintype.card StrongFiber := by
  have hK : 1 ≤ strongFiberK := strongFiberK_pos
  have hcard := strongFiberK_sq_le_card
  nlinarith [hK, hcard]

theorem strongFiberDegree_pos : 0 < strongFiberDegree := by
  have h := two_le_card_StrongFiber
  rw [strongFiberDegree_eq]
  omega

/-! ### Graph data for the explicit family

`strongFiberLabel` selects a fiber label with the required cardinality and character-sum bounds.
`strongExpanderGraphAtCount` builds from it the graph, its edge type and a spectral witness, so
that the recursive encoding layers can refer to one named graph for each index `m`.
-/

/-- A fiber label for the MGG lift on `m`, chosen so that every label set has `strongFiberD`
elements and satisfies the character-sum bound `strongBoundConst` (`exists_strongFiberLabel`). -/
noncomputable def strongFiberLabel (m : ℕ) :
    FiberLabel StrongFiber (Word (Fin 8) strongFiberT)
      (wordInv (mggPP m)) :=
  Classical.choose (exists_strongFiberLabel m)

theorem strongFiberLabel_card (m : ℕ) (w : Word (Fin 8) strongFiberT) :
    ((strongFiberLabel m).C w).card = strongFiberD :=
  (Classical.choose_spec (exists_strongFiberLabel m)).1 w

theorem strongFiberLabel_eta (m : ℕ) (ψ : AddChar StrongFiber ℂ)
    (w : Word (Fin 8) strongFiberT) (hψ : ψ ≠ 1) :
    ‖FiberSpectralAssembly.eta (strongFiberLabel m) ψ w‖ ≤ strongBoundConst :=
  (Classical.choose_spec (exists_strongFiberLabel m)).2 ψ w hψ

/-- The construction at a vertex count presented in any convenient form.  Factoring the count out
of the construction keeps `V`, `E` and `graph` *definitionally* the same for every presentation:
the commuted form below is then not an `Eq.rec` transport but the same term at another index, so
`(strongExpanderGraphAtMul m hm).V` reduces to `LVtx m × StrongFiber` by `rfl`. -/
noncomputable def strongExpanderGraphAtCount (m : ℕ) (hm : 2 ≤ m) (N : ℕ)
    (hN : 5 * m ^ 2 * strongFiberQ = N) :
    ExpanderGraphAt strongFiberDegree strongFiberTheta N := by
  letI : NeZero m := ⟨by omega⟩
  let L := strongFiberLabel m
  letI : DecidableRel (fiberGraph L).Adj := Classical.decRel _
  have hcardV : Fintype.card (LVtx m × StrongFiber) = N := by
    rw [Fintype.card_prod, MGGLift.card_LVtx, card_StrongFiber]
    exact hN
  have hDpos : (0 : ℝ) < ((Fintype.card StrongFiber - 1 : ℕ) : ℝ) := by
    have h := strongFiberDegree_pos
    rw [strongFiberDegree_eq] at h
    exact_mod_cast h
  let W : TannerCode.SpectralWitness (fiberGraphRegular L) strongFiberTheta :=
    Classical.choice (nonempty_spectralWitness_of_quadForm (fiberGraphRegular L)
      (θ := strongFiberTheta) (by nlinarith [strongFiberTheta_lt_one, hDpos])
      (fun f hf => strongFiberGraph_quadForm_bound L
        (fun w => strongFiberLabel_card m w)
        (fun ψ w hψ => strongFiberLabel_eta m ψ w hψ) f hf))
  exact { V := LVtx m × StrongFiber
          E := OrientedEdges (fiberGraph L)
          graph := fiberGraphRegular L
          card_V := hcardV
          witness := W }

/-- The strong expander for index `m ≥ 2`: a `strongFiberDegree`-regular graph on
`5 * m ^ 2 * strongFiberQ` vertices with normalized spectral bound `strongFiberTheta`. -/
noncomputable def strongExpanderGraphAt (m : ℕ) (hm : 2 ≤ m) :
    ExpanderGraphAt strongFiberDegree strongFiberTheta
      (5 * m ^ 2 * strongFiberQ) :=
  strongExpanderGraphAtCount m hm _ rfl

/-- The strong expander `strongExpanderGraphAt m hm` with its vertex count written as
`(5 * strongFiberQ) * m ^ 2`, the form `c * m ^ 2` used by
`exists_explicit_dense_expander_for_half_layer`. -/
noncomputable def strongExpanderGraphAtMul (m : ℕ) (hm : 2 ≤ m) :
    ExpanderGraphAt strongFiberDegree strongFiberTheta
      ((5 * strongFiberQ) * m ^ 2) :=
  strongExpanderGraphAtCount m hm _ (by ring)

theorem nonempty_strongExpanderGraphAt (m : ℕ) (hm : 2 ≤ m) :
    Nonempty (ExpanderGraphAt strongFiberDegree strongFiberTheta
      (5 * m ^ 2 * strongFiberQ)) := by
  exact ⟨strongExpanderGraphAt m hm⟩

/-- Strong expanders (degree `strongFiberDegree`, normalized spectral bound `strongFiberTheta`)
exist at a dense set of vertex counts. -/
theorem denseSizes_strongExpanderGraphAt :
    DenseSizes (fun n =>
      Nonempty (ExpanderGraphAt strongFiberDegree strongFiberTheta n)) := by
  have hc : 0 < 5 * strongFiberQ := Nat.mul_pos (by norm_num) strongFiberQ_pos
  refine DenseSizes.mono (denseSizes_const_mul_sq hc) ?_
  rintro n ⟨m, hm, rfl⟩
  have hrw : 5 * strongFiberQ * m ^ 2 = 5 * m ^ 2 * strongFiberQ := by ring
  rw [hrw]
  exact nonempty_strongExpanderGraphAt m hm

/-! ## A high-rate local code -/

theorem strongPow_two_dvd_degree : 1024 ∣ strongFiberDegree := by
  have hpow : 1024 ∣ strongFiberK := by
    refine ⟨2 ^ (3 * strongFiberT - 10), ?_⟩
    have hK : strongFiberK = 2 ^ (3 * strongFiberT) := by
      unfold strongFiberK
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    calc
      strongFiberK = 2 ^ (3 * strongFiberT) := hK
      _ = 2 ^ 10 * 2 ^ (3 * strongFiberT - 10) := by
        calc
          2 ^ (3 * strongFiberT) =
              2 ^ (10 + (3 * strongFiberT - 10)) := by
                congr 1
                norm_num [strongFiberT]
          _ = 2 ^ 10 * 2 ^ (3 * strongFiberT - 10) := by rw [pow_add]
      _ = 1024 * 2 ^ (3 * strongFiberT - 10) := by norm_num
  exact dvd_trans hpow strongFiberK_dvd_degree

theorem strongDegree_eq_1024_mul (n : ℕ) (hn : strongFiberDegree = 1024 * n) :
    n = strongFiberDegree / 1024 := by
  rw [hn]
  simp [Nat.mul_comm]

theorem strongBall_bound (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (((1024 * n).choose j : ℕ) : ℝ)) *
        (1023 ^ (1023 * n) / 1024 ^ (1024 * n)) ≤ 1 := by
  have h := sum_choose_mul_pow_le_one (D := 1024 * n) (k := n) (lam := 1 / 1024)
    (by norm_num) (by norm_num) (by omega)
  have hsub : 1024 * n - n = 1023 * n := by omega
  rw [hsub] at h
  have h1024 : (1024 : ℝ) ^ (1024 * n) =
      1024 ^ n * 1024 ^ (1023 * n) := by
    rw [← pow_add]
    congr 1
    omega
  have hrw : ((1 : ℝ) / 1024) ^ n * (1 - 1 / 1024) ^ (1023 * n) =
      1023 ^ (1023 * n) / 1024 ^ (1024 * n) := by
    rw [show (1 : ℝ) - 1 / 1024 = 1023 / 1024 by norm_num,
      div_pow, div_pow, one_pow, h1024, div_mul_div_comm, one_mul]
  rw [hrw] at h
  exact h

set_option maxRecDepth 100000 in
theorem strongBaseCount :
    (2 : ℕ) ^ 820 * 1024 ^ 1024 < 2 ^ 1024 * 1023 ^ 1023 := by
  decide +kernel

theorem strongCountNumeral (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℕ) ^ (820 * n) * 1024 ^ (1024 * n) <
      2 ^ (1024 * n) * 1023 ^ (1023 * n) := by
  have hpow := pow_lt_pow_left₀ strongBaseCount
    (by positivity) (by omega : n ≠ 0)
  have hleft : ((2 : ℕ) ^ 820 * 1024 ^ 1024) ^ n =
      2 ^ (820 * n) * 1024 ^ (1024 * n) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have hright : (2 ^ 1024 * 1023 ^ 1023 : ℕ) ^ n =
      2 ^ (1024 * n) * 1023 ^ (1023 * n) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [← hleft, ← hright]
  exact hpow

theorem strongGvCount (n : ℕ) (hn : 1 ≤ n) :
    ∀ i < 820 * n + 1,
      2 ^ i * (∑ j ∈ Finset.range (n + 1), ((1024 * n).choose j)) < 2 ^ (1024 * n) := by
  refine forall_lt_gvCount_of_pred (by omega) ?_
  have hS := strongBall_bound n
  have hnum : (0 : ℝ) < 1023 ^ (1023 * n) := by positivity
  have hden : (0 : ℝ) < 1024 ^ (1024 * n) := by positivity
  set S : ℝ := ∑ j ∈ Finset.range (n + 1), (((1024 * n).choose j : ℕ) : ℝ) with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have hSle : S * 1023 ^ (1023 * n) ≤ 1024 ^ (1024 * n) := by
    rw [mul_div_assoc'] at hS
    rw [div_le_one hden] at hS
    exact hS
  have hkey : (2 : ℝ) ^ (820 * n) * 1024 ^ (1024 * n) <
      2 ^ (1024 * n) * 1023 ^ (1023 * n) := by
    exact_mod_cast strongCountNumeral n hn
  have hfinal : (2 : ℝ) ^ (820 * n) * S < 2 ^ (1024 * n) := by
    have hstep : (2 : ℝ) ^ (820 * n) * S * 1023 ^ (1023 * n) <
        2 ^ (1024 * n) * 1023 ^ (1023 * n) := by
      have hleft0 := mul_le_mul_of_nonneg_left hSle
        (show (0 : ℝ) ≤ 2 ^ (820 * n) by positivity)
      have hleft' : (2 : ℝ) ^ (820 * n) * S * 1023 ^ (1023 * n) ≤
          (2 : ℝ) ^ (820 * n) * 1024 ^ (1024 * n) := by
        calc
          (2 : ℝ) ^ (820 * n) * S * 1023 ^ (1023 * n) =
              (2 : ℝ) ^ (820 * n) *
                (S * 1023 ^ (1023 * n)) := by ring
          _ ≤ (2 : ℝ) ^ (820 * n) * 1024 ^ (1024 * n) := hleft0
      exact lt_of_le_of_lt hleft' hkey
    have hSlt : (2 : ℝ) ^ (820 * n) * S < 2 ^ (1024 * n) :=
      lt_of_mul_lt_mul_right hstep (le_of_lt hnum)
    exact hSlt
  have hcast : ((2 ^ (820 * n) *
      (∑ j ∈ Finset.range (n + 1), ((1024 * n).choose j)) : ℕ) : ℝ) <
      ((2 ^ (1024 * n) : ℕ) : ℝ) := by
    push_cast
    simpa [hSdef] using hfinal
  exact_mod_cast hcast

/-! ### The systematic local-code parameters

The local code in Spielman's Definition 16 has one coordinate for each edge in a right-vertex
cluster and a constant number of additional check coordinates.  The following Gilbert–Varshamov
(GV) instance uses `1024 n` message coordinates and `256 n - 1` check coordinates.  Its total
length is `1280 n - 1` and its distance is at least `n + 1`, so its message rate exceeds `4/5` and
its relative distance is bounded below by a positive constant.  These are the parameters needed
by the systematic circuit in `Codes.Spielman.LocalCircuit`.
-/

theorem strongGeneratorBall_bound (n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.range (n + 1), (((1280 * n - 1).choose j : ℕ) : ℝ)) *
        (1023 ^ (1279 * n - 1) / 1024 ^ (1280 * n - 1)) ≤ 1 := by
  have h := sum_choose_mul_pow_le_one (D := 1280 * n - 1) (k := n) (lam := 1 / 1024)
    (by norm_num) (by norm_num) (by omega)
  have hsub : 1280 * n - 1 - n = 1279 * n - 1 := by omega
  rw [hsub] at h
  have h1024 : (1024 : ℝ) ^ (1280 * n - 1) =
      1024 ^ n * 1024 ^ (1279 * n - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hrw : ((1 : ℝ) / 1024) ^ n *
      (1 - 1 / 1024) ^ (1279 * n - 1) =
      1023 ^ (1279 * n - 1) / 1024 ^ (1280 * n - 1) := by
    rw [show (1 : ℝ) - 1 / 1024 = 1023 / 1024 by norm_num,
      div_pow, div_pow, one_pow, h1024, div_mul_div_comm, one_mul]
  rw [hrw] at h
  exact h

set_option maxRecDepth 100000 in
theorem strongGeneratorBaseCount :
    (2 : ℕ) ^ 1024 * 1024 ^ 1280 < 2 ^ 1280 * 1023 ^ 1279 := by
  decide +kernel

theorem strongGeneratorCountNumeral (n : ℕ) (hn : 1 ≤ n) :
    2 ^ (1024 * n - 1) * 1024 ^ (1280 * n - 1) <
      2 ^ (1280 * n - 1) * 1023 ^ (1279 * n - 1) := by
  have hpow := pow_lt_pow_left₀ strongGeneratorBaseCount
    (by positivity) (by omega : n ≠ 0)
  have hleft : ((2 : ℕ) ^ 1024 * 1024 ^ 1280) ^ n =
      2 ^ (1024 * n) * 1024 ^ (1280 * n) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have hright : (2 ^ 1280 * 1023 ^ 1279 : ℕ) ^ n =
      2 ^ (1280 * n) * 1023 ^ (1279 * n) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have hpow' : 2 ^ (1024 * n) * 1024 ^ (1280 * n) <
      2 ^ (1280 * n) * 1023 ^ (1279 * n) := by
    rw [← hleft, ← hright]
    exact hpow
  let L : ℕ := 2 ^ (1024 * n - 1) * 1024 ^ (1280 * n - 1)
  let R : ℕ := 2 ^ (1280 * n - 1) * 1023 ^ (1279 * n - 1)
  have hL : L * (2 * 1024) = 2 ^ (1024 * n) * 1024 ^ (1280 * n) := by
    dsimp [L]
    have h2 : 2 ^ (1024 * n - 1) * 2 = 2 ^ (1024 * n) := by
      rw [show 1024 * n = (1024 * n - 1) + 1 by omega, pow_succ]
      congr 1
    have h1024 : 1024 ^ (1280 * n - 1) * 1024 = 1024 ^ (1280 * n) := by
      rw [show 1280 * n = (1280 * n - 1) + 1 by omega, pow_succ]
      congr 1
    calc
      2 ^ (1024 * n - 1) * 1024 ^ (1280 * n - 1) * (2 * 1024) =
          (2 ^ (1024 * n - 1) * 2) *
            (1024 ^ (1280 * n - 1) * 1024) := by ring
      _ = 2 ^ (1024 * n) * 1024 ^ (1280 * n) := by rw [h2, h1024]
  have hR : R * (2 * 1023) = 2 ^ (1280 * n) * 1023 ^ (1279 * n) := by
    dsimp [R]
    have h2 : 2 ^ (1280 * n - 1) * 2 = 2 ^ (1280 * n) := by
      rw [show 1280 * n = (1280 * n - 1) + 1 by omega, pow_succ]
      congr 1
    have h1023 : 1023 ^ (1279 * n - 1) * 1023 = 1023 ^ (1279 * n) := by
      rw [show 1279 * n = (1279 * n - 1) + 1 by omega, pow_succ]
      congr 1
    calc
      2 ^ (1280 * n - 1) * 1023 ^ (1279 * n - 1) * (2 * 1023) =
          (2 ^ (1280 * n - 1) * 2) *
            (1023 ^ (1279 * n - 1) * 1023) := by ring
      _ = 2 ^ (1280 * n) * 1023 ^ (1279 * n) := by rw [h2, h1023]
  have hstep : L * (2 * 1024) < R * (2 * 1024) := by
    calc
      L * (2 * 1024) = 2 ^ (1024 * n) * 1024 ^ (1280 * n) := hL
      _ < 2 ^ (1280 * n) * 1023 ^ (1279 * n) := hpow'
      _ = R * (2 * 1023) := hR.symm
      _ < R * (2 * 1024) := by
        exact Nat.mul_lt_mul_of_pos_left (by norm_num : 2 * 1023 < 2 * 1024)
          (by positivity)
  exact (Nat.mul_lt_mul_right (by norm_num : 0 < 2 * 1024)).mp hstep

theorem strongGeneratorGvCount (n : ℕ) (hn : 1 ≤ n) :
    ∀ i < 1024 * n,
      2 ^ i * (∑ j ∈ Finset.range (n + 1), ((1280 * n - 1).choose j)) <
        2 ^ (1280 * n - 1) := by
  refine forall_lt_gvCount_of_pred (by omega) ?_
  have hS := strongGeneratorBall_bound n hn
  have hnum : (0 : ℝ) < 1023 ^ (1279 * n - 1) := by positivity
  have hden : (0 : ℝ) < 1024 ^ (1280 * n - 1) := by positivity
  set S : ℝ := ∑ j ∈ Finset.range (n + 1), (((1280 * n - 1).choose j : ℕ) : ℝ) with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have hSle : S * 1023 ^ (1279 * n - 1) ≤ 1024 ^ (1280 * n - 1) := by
    rw [mul_div_assoc'] at hS
    rw [div_le_one hden] at hS
    exact hS
  have hkey : (2 : ℝ) ^ (1024 * n - 1) * 1024 ^ (1280 * n - 1) <
      2 ^ (1280 * n - 1) * 1023 ^ (1279 * n - 1) := by
    exact_mod_cast strongGeneratorCountNumeral n hn
  have hfinal : (2 : ℝ) ^ (1024 * n - 1) * S < 2 ^ (1280 * n - 1) := by
    have hstep : (2 : ℝ) ^ (1024 * n - 1) * S * 1023 ^ (1279 * n - 1) <
        2 ^ (1280 * n - 1) * 1023 ^ (1279 * n - 1) := by
      have hleft0 := mul_le_mul_of_nonneg_left hSle
        (show (0 : ℝ) ≤ 2 ^ (1024 * n - 1) by positivity)
      have hleft' : (2 : ℝ) ^ (1024 * n - 1) * S * 1023 ^ (1279 * n - 1) ≤
          (2 : ℝ) ^ (1024 * n - 1) * 1024 ^ (1280 * n - 1) := by
        calc
          (2 : ℝ) ^ (1024 * n - 1) * S * 1023 ^ (1279 * n - 1) =
              (2 : ℝ) ^ (1024 * n - 1) *
                (S * 1023 ^ (1279 * n - 1)) := by ring
          _ ≤ (2 : ℝ) ^ (1024 * n - 1) * 1024 ^ (1280 * n - 1) := hleft0
      exact lt_of_le_of_lt hleft' hkey
    have hSlt : (2 : ℝ) ^ (1024 * n - 1) * S < 2 ^ (1280 * n - 1) :=
      lt_of_mul_lt_mul_right hstep (le_of_lt hnum)
    exact hSlt
  have hcast : ((2 ^ (1024 * n - 1) *
      (∑ j ∈ Finset.range (n + 1), ((1280 * n - 1).choose j)) : ℕ) : ℝ) <
      ((2 ^ (1280 * n - 1) : ℕ) : ℝ) := by
    push_cast
    simpa [hSdef] using hfinal
  exact_mod_cast hcast

/-- The local code of the strong Tanner layers: for some `n ≥ 1` with
`strongFiberDegree = 1024 * n`, a binary linear code of length `strongFiberDegree + (256 * n - 1)`
and dimension `1024 * n` whose nonzero codewords have weight at least `n + 1`. -/
theorem exists_strongGeneratorCode :
    ∃ (n : ℕ)
      (S : Submodule (ZMod 2)
        (Fin (strongFiberDegree + (256 * n - 1)) → ZMod 2)),
      strongFiberDegree = 1024 * n ∧ 1 ≤ n ∧
      Module.finrank (ZMod 2) S = 1024 * n ∧
      ∀ x ∈ S, x ≠ 0 → n + 1 ≤ hammingWeight x := by
  obtain ⟨n, hn⟩ := strongPow_two_dvd_degree
  have hn1 : 1 ≤ n := by
    have hK := strongFiberK_pos
    have hD := strongFiberDegree_pos
    omega
  have hcount : ∀ i < 1024 * n,
      2 ^ i * (∑ j ∈ Finset.range (n + 1),
        (strongFiberDegree + (256 * n - 1)).choose j) <
        2 ^ (strongFiberDegree + (256 * n - 1)) := by
    have htotal : strongFiberDegree + (256 * n - 1) = 1280 * n - 1 := by
      rw [hn]
      omega
    simpa [htotal] using strongGeneratorGvCount n hn1
  obtain ⟨S, hdim, hdist⟩ :=
    exists_gvCode (strongFiberDegree + (256 * n - 1)) (n + 1) (by omega)
      (1024 * n) hcount
  refine ⟨n, S, hn, hn1, hdim, fun x hx hxne => ?_⟩
  have h := hdist x hx hxne
  simpa [hammingWeight, gvWeight, Finset.filter_congr_decidable] using h

/-- A binary linear code of length `strongFiberDegree = 1024 * n` and dimension `820 * n + 1`
whose nonzero codewords have weight at least `n + 1`. -/
theorem exists_highRateLocalCode :
    ∃ (n : ℕ) (S : Submodule (ZMod 2) (Fin (strongFiberDegree) → ZMod 2)),
      strongFiberDegree = 1024 * n ∧ 1 ≤ n ∧
      Module.finrank (ZMod 2) S = 820 * n + 1 ∧
      ∀ x ∈ S, x ≠ 0 → n + 1 ≤ hammingWeight x := by
  obtain ⟨n, hn⟩ := strongPow_two_dvd_degree
  have hn1 : 1 ≤ n := by
    have hK := strongFiberK_pos
    have hD := strongFiberDegree_pos
    omega
  have hcount : ∀ i < 820 * n + 1,
      2 ^ i * (∑ j ∈ Finset.range (n + 1), (strongFiberDegree.choose j)) <
        2 ^ strongFiberDegree := by
    rw [hn]
    exact strongGvCount n hn1
  obtain ⟨S, hdim, hdist⟩ :=
    exists_gvCode strongFiberDegree (n + 1) (by omega) (820 * n + 1) hcount
  refine ⟨n, S, hn, hn1, hdim, fun x hx hxne => ?_⟩
  have h := hdist x hx hxne
  simpa [hammingWeight, gvWeight, Finset.filter_congr_decidable] using h

end
end Codes.Spielman
