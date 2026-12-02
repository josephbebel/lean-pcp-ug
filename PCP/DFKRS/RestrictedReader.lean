import PCP.Composition.Soundness
import PCP.DFKRS.Reader
import PCP.DFKRS.Extensions.Basic

/-!
# Restricted active readers: composition and extensions (DFKRS Section 4)

Section 4 of Dinur–Fischer–Kindler–Raz–Safra (DFKRS), "PCP characterizations of NP, towards a
polynomially-small error-probability", builds its Composition-Recursion (CR) reader from
*restricted* readers (Definition 4.1): readers whose local-tests and evaluators are linear forms in
reads of several *active* domains and in auxiliary variables, and whose soundness is required only
for assignments in which every active domain is a feasible LDF. `ActiveReadTupleData` is this
syntax; the active domains may have arbitrary degree parameters, and `toMultiLinear` turns a
reader with linear active domains into the `MultiLinearActiveReadTupleData` that the final
coefficient replacement of §4.6 (`PCP.DFKRS.Reader`) acts on.

## Main results

* `ActiveReadTupleData.composeActive`: the composition `L ∘ M` of §4.5, which replaces the active
  reads of each outer local reader by the evaluators of an inner reader.
* `ActiveReadTupleData.composeActive_activeSound_of_innerActiveSound_and_domainAssignments`:
  Lemma 4.21. If the outer reader is `(ρ, ε)`-sound, the inner readers are `(ρ₀, εp)`-sound, the
  active domain is the full cube and `4 · deg/|F| ≤ ρ₀²`, the composed reader is
  `(ρ, εp + (2/ρ₀) ε)`-sound. The proof splits erroneous samples into peripheral ones (the inner
  reader errs) and core ones, and bounds the core mass by counting `ρ₀`-permissible LDFs with
  Claim 4.14 (`domainPermissibleLDFs_card_le_two_div_of_square_gap_of_param_eq_univ`).
* `ActiveReadTupleData.extendActive_activeSound`: Proposition 4.18. Replacing each active domain
  by an extension (`Domain.PaperExtension`, Definition 4.17) preserves restricted soundness; good
  active encodings extend forward through `encodeGood`, and feasible active assignments restrict
  backward through `restrictFeasible`.
* `SharedActiveReadTupleFamily`: the same constructions for families of readers indexed by
  equations and sharing one variable space.
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {D ADom : Domain F} {Rand : Type} {k : ℕ}

namespace LinearForm

variable {Var : Type*}

omit [Fintype F] [DecidableEq F] in
/-- Evaluation of a finite linear form depends only on the assignment on its
declared support. In the composition procedure only the active reads in the support of an outer
local reader are substituted by inner evaluators. -/
theorem eval_congr_on_support (L : LinearForm F Var) {A B : Var → F}
    (h : ∀ v, v ∈ L.support → A v = B v) :
    L.eval A = L.eval B := by
  unfold eval
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  rw [h v hv]

omit [Fintype F] [DecidableEq F] in
/-- Any variable in a form belonging to a list lies in the union support of the
list. -/
theorem mem_listSupport_of_mem [DecidableEq Var] {Ls : List (LinearForm F Var)}
    {L : LinearForm F Var} (hL : L ∈ Ls) {v : Var} (hv : v ∈ L.support) :
    v ∈ listSupport Ls := by
  induction Ls with
  | nil =>
      simp at hL
  | cons L₀ Ls ih =>
      simp only [List.mem_cons] at hL
      rw [listSupport_cons]
      rcases hL with hL | hL
      · subst L₀
        exact Finset.mem_union_left _ hv
      · exact Finset.mem_union_right _ (ih hL)

end LinearForm

omit [Fintype F] in
/-- Assignment to coded reads for many active domains of arbitrary degree.
Each read code chooses an active domain and a point of that domain; auxiliary
variables keep their values `auxEncoding`. -/
def activeReadEncoding {q : ℕ} {Act Read Aux : Type}
    (readAct : Read → Act) (readPoint : Read → Fin ADom.dim → F)
    (active : Act → LDF F ADom.dim q) (auxEncoding : Aux → F) :
    LinearActiveReadVar Read Aux → F
  | Sum.inl r => (active (readAct r)).eval (readPoint r)
  | Sum.inr v => auxEncoding v

namespace Domain

/-- For a full-parameter domain (`param = univ`), the intrinsic domain
matching fraction is the ambient uniform point-agreement probability used in
DFKRS Claim 4.14. -/
theorem matchingFraction_eq_eventProb_of_param_eq_univ
    (D : Domain F) (hparam : D.param = Finset.univ)
    (a : D.Assignment) (p : LDF F D.dim D.upperDeg) :
    D.matchingFraction a p =
      Probability.eventProb (fun x : Fin D.dim → F => p.eval x = a x) := by
  classical
  rw [DHK.eventProb_eq_card_filter_div
    (fun x : Fin D.dim → F => p.eval x = a x)]
  unfold matchingFraction
  rw [hparam, Finset.card_univ]

end Domain

/-- The finite set of `ρ`-permissible LDFs for a domain assignment. Claim 4.14 bounds its
cardinality in the proof of Lemma 4.21. -/
noncomputable def domainPermissibleLDFs
    (D : Domain F) (a : D.Assignment) (ρ : ℝ) :
    Finset (LDF F D.dim D.upperDeg) := by
  classical
  exact Finset.univ.filter (fun f : LDF F D.dim D.upperDeg =>
    D.IsPermissible ρ a f)

/-- Membership in the canonical domain permissible list is exactly
`Domain.IsPermissible`. -/
theorem mem_domainPermissibleLDFs_iff
    (D : Domain F) (a : D.Assignment) (ρ : ℝ)
    (f : LDF F D.dim D.upperDeg) :
    f ∈ domainPermissibleLDFs D a ρ ↔ D.IsPermissible ρ a f := by
  classical
  unfold domainPermissibleLDFs
  simp

/-- Claim 4.14 gap-form count for the canonical permissible list over a
full-parameter domain.  The full-parameter hypothesis is essential: the
paper's distance/counting estimate is over the ambient cube, while
`Domain.IsPermissible` is intrinsically over `D.param`. -/
theorem domainPermissibleLDFs_card_mul_le_two_of_param_eq_univ
    (D : Domain F) (hparam : D.param = Finset.univ)
    (a : D.Assignment) (ρ : ℝ)
    (hgap :
      (((domainPermissibleLDFs D a ρ).card : ℝ) - 1) *
        ((D.upperDeg : ℝ) / (Fintype.card F : ℝ)) ≤ ρ) :
    ((domainPermissibleLDFs D a ρ).card : ℝ) * ρ ≤ 2 := by
  classical
  let Per := domainPermissibleLDFs D a ρ
  have hdistinct :
      ∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly := by
    intro p _ q _ hne
    exact LDF.poly_ne_of_ne hne
  have hperm :
      ∀ p ∈ Per, ρ ≤ Probability.eventProb (fun x : Fin D.dim → F => p.eval x = a x) := by
    intro p hp
    have hpPerm : D.IsPermissible ρ a p :=
      (mem_domainPermissibleLDFs_iff D a ρ p).mp hp
    unfold Domain.IsPermissible at hpPerm
    rwa [D.matchingFraction_eq_eventProb_of_param_eq_univ hparam a p] at hpPerm
  exact ldf_permissible_count_le (F := F) (d := D.dim)
    (r := D.upperDeg) a ρ Per hdistinct hperm hgap

/-- Division form of the full-parameter-domain Claim 4.14 gap count. -/
theorem domainPermissibleLDFs_card_le_two_div_of_param_eq_univ
    (D : Domain F) (hparam : D.param = Finset.univ)
    (a : D.Assignment) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hgap :
      (((domainPermissibleLDFs D a ρ).card : ℝ) - 1) *
        ((D.upperDeg : ℝ) / (Fintype.card F : ℝ)) ≤ ρ) :
    ((domainPermissibleLDFs D a ρ).card : ℝ) ≤ 2 / ρ := by
  rw [le_div_iff₀ hρ_pos]
  exact domainPermissibleLDFs_card_mul_le_two_of_param_eq_univ D hparam a ρ hgap

/-- Paper Claim 4.14 square-gap count for a full-parameter domain: if
`4 · r/|F| ≤ ρ²`, then the canonical `ρ`-permissible list has cardinality at
most `2/ρ`.  This is the domain-general version needed by Lemma 4.21's
permissible-target counting. -/
theorem domainPermissibleLDFs_card_le_two_div_of_square_gap_of_param_eq_univ
    (D : Domain F) (hparam : D.param = Finset.univ)
    (a : D.Assignment) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hsquare : 4 * ((D.upperDeg : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ 2) :
    ((domainPermissibleLDFs D a ρ).card : ℝ) ≤ 2 / ρ := by
  classical
  let Per := domainPermissibleLDFs D a ρ
  let R : ℝ := (D.upperDeg : ℝ) / (Fintype.card F : ℝ)
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    positivity
  have hsquareR : 4 * R ≤ ρ ^ 2 := by
    simpa [R] using hsquare
  have h2R : 2 * R ≤ ρ ^ 2 := by
    nlinarith [hsquareR, hR_nonneg]
  have htwo_div_mul_R_le : (2 / ρ) * R ≤ ρ := by
    have hdiv : (2 * R) / ρ ≤ ρ := by
      rw [div_le_iff₀ hρ_pos]
      nlinarith [h2R]
    have hrewrite : (2 / ρ) * R = (2 * R) / ρ := by
      ring
    rw [hrewrite]
    exact hdiv
  by_contra hnot
  have htoo_big : 2 / ρ < (Per.card : ℝ) := not_le.mp hnot
  let l : ℕ := Nat.floor (2 / ρ) + 1
  have htwo_div_nonneg : 0 ≤ 2 / ρ := by
    positivity
  have hfloor_lt : Nat.floor (2 / ρ) < Per.card := by
    exact (Nat.floor_lt htwo_div_nonneg).2 htoo_big
  have hl_le_card : l ≤ Per.card := Nat.succ_le_of_lt hfloor_lt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hl_le_card
  have hT_distinct :
      ∀ p ∈ T, ∀ q ∈ T, p ≠ q → p.poly ≠ q.poly := by
    intro p _ q _ hne
    exact LDF.poly_ne_of_ne hne
  have hT_perm :
      ∀ p ∈ T, ρ ≤ Probability.eventProb (fun x : Fin D.dim → F => p.eval x = a x) := by
    intro p hpT
    have hpPer : p ∈ Per := hTsub hpT
    have hpPerm : D.IsPermissible ρ a p :=
      (mem_domainPermissibleLDFs_iff D a ρ p).mp hpPer
    unfold Domain.IsPermissible at hpPerm
    rwa [D.matchingFraction_eq_eventProb_of_param_eq_univ hparam a p] at hpPerm
  have hl_gt_two_div : 2 / ρ < (l : ℝ) := by
    have hfloor_self : (2 / ρ : ℝ) < (Nat.floor (2 / ρ) : ℕ) + 1 :=
      Nat.lt_floor_add_one (2 / ρ)
    simp [l] at hfloor_self ⊢
    exact hfloor_self
  have hl_minus_one_le : (l : ℝ) - 1 ≤ 2 / ρ := by
    have hfloor_le : ((Nat.floor (2 / ρ) : ℕ) : ℝ) ≤ 2 / ρ :=
      Nat.floor_le htwo_div_nonneg
    simp [l]
    linarith
  have hTcard_real : (T.card : ℝ) = (l : ℝ) := by
    exact_mod_cast hTcard
  have hgapT :
      ((T.card : ℝ) - 1) * ((D.upperDeg : ℝ) / (Fintype.card F : ℝ)) ≤ ρ := by
    have hleft : ((T.card : ℝ) - 1) * R ≤ (2 / ρ) * R := by
      rw [hTcard_real]
      exact mul_le_mul_of_nonneg_right hl_minus_one_le hR_nonneg
    exact hleft.trans htwo_div_mul_R_le
  have hcount :
      (T.card : ℝ) * ρ ≤ 2 :=
    ldf_permissible_count_le (F := F) (d := D.dim)
      (r := D.upperDeg) a ρ T hT_distinct hT_perm (by
        simpa [R] using hgapT)
  have hlt_count : 2 < (T.card : ℝ) * ρ := by
    have hmul := mul_lt_mul_of_pos_right hl_gt_two_div hρ_pos
    have hcancel : (2 / ρ) * ρ = 2 := by
      field_simp [ne_of_gt hρ_pos]
    rw [hTcard_real]
    linarith
  exact not_lt_of_ge hcount hlt_count

namespace DHK

omit F [Field F] [Fintype F] [DecidableEq F] in
/-- A finite partition identity for uniform event probabilities. Summing the
events `{ω | tag ω = g ∧ E g ω}` over all fibers `g` is exactly the probability
of the event using the fiber selected by the sample, `{ω | E (tag ω) ω}`. -/
theorem eventProb_fiber_sum_eq {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (tag : Ω → Γ) (E : Γ → Ω → Prop) :
    (∑ g : Γ, Probability.eventProb (fun ω : Ω => tag ω = g ∧ E g ω)) =
      Probability.eventProb (fun ω : Ω => E (tag ω) ω) := by
  classical
  unfold Probability.eventProb Probability.avg
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro ω _hω
  rw [Finset.sum_eq_single (tag ω)]
  · simp
  · intro g _hg hne
    have hneq : tag ω ≠ g := by
      intro h
      exact hne h.symm
    simp [hneq]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ (tag ω)))

end DHK

/-- Linear-form syntax of a restricted reader (DFKRS Definition 4.1) with many active domains,
all copies of one domain `ADom`. Its local tests and evaluators are linear forms in active reads
and auxiliary variables; soundness (`ActiveSound`) is required only for assignments whose active
components are feasible LDFs on `ADom`. -/
structure ActiveReadTupleData (D ADom : Domain F) (Rand : Type)
    (k : ℕ) (Act Read Aux : Type) where
  /-- The tuple of base-domain points evaluated by this reader. -/
  xs : Fin k → (Fin D.dim → F)
  /-- The active domain used by a read code. -/
  readAct : Read → Act
  /-- The point of that active domain read by the code. -/
  readPoint : Read → Fin ADom.dim → F
  /-- Every active read is a variable in the active domain parameter set. -/
  readPoint_mem : ∀ r, readPoint r ∈ ADom.param
  /-- Original base-domain table variables are represented among auxiliaries. -/
  domainVarAux : (Fin D.dim → F) → Aux
  /-- Local-test equations over active-read and auxiliary variables. -/
  localTests : Rand → List (LinearForm F (LinearActiveReadVar Read Aux))
  /-- Evaluator forms over active-read and auxiliary variables. -/
  evaluators : Rand → Fin k → LinearForm F (LinearActiveReadVar Read Aux)
  /-- Good-assignment encoding for every active domain. -/
  activeEncoding : LDF F D.dim D.lowerDeg → Act → LDF F ADom.dim ADom.lowerDeg
  /-- Good-assignment encoding of auxiliary variables. -/
  auxEncoding : LDF F D.dim D.lowerDeg → Aux → F
  /-- Auxiliary domain-table variables agree with the encoded base LDF. -/
  encoding_domain :
    ∀ (f : LDF F D.dim D.lowerDeg) (x : Fin D.dim → F),
      auxEncoding f (domainVarAux x) = f.eval x
  /-- Every local test accepts the active/auxiliary encoding. -/
  encoding_accepts :
    ∀ (f : LDF F D.dim D.lowerDeg) (ω : Rand),
      ∀ L ∈ localTests ω,
        L.eval (activeReadEncoding readAct readPoint (activeEncoding f) (auxEncoding f)) = 0
  /-- Every evaluator returns the requested base-domain value. -/
  encoding_evaluator :
    ∀ (f : LDF F D.dim D.lowerDeg) (ω : Rand) (i : Fin k),
      (evaluators ω i).eval
          (activeReadEncoding readAct readPoint (activeEncoding f) (auxEncoding f)) =
        f.eval (xs i)

namespace ActiveReadTupleData

variable {Act Read Aux : Type}
variable [DecidableEq Read] [DecidableEq Act] [DecidableEq Aux]

namespace LinearActiveReadVar

omit [Fintype F] in
/-- Extract the active read codes from a finite set of active-read/auxiliary
variables by keeping only the `Sum.inl` side. -/
def readPartSupport (s : Finset (LinearActiveReadVar Read Aux)) : Finset Read :=
  s.biUnion fun v =>
    match v with
    | Sum.inl r => {r}
    | Sum.inr _ => ∅

omit [Fintype F] [DecidableEq Aux] in
/-- Projecting to active read codes cannot increase support cardinality. -/
theorem readPartSupport_card_le (s : Finset (LinearActiveReadVar Read Aux)) :
    (readPartSupport s).card ≤ s.card := by
  unfold readPartSupport
  calc
    (s.biUnion fun v =>
        match v with
        | Sum.inl r => {r}
        | Sum.inr _ => ∅).card
        ≤ s.card * 1 := by
          exact Finset.card_biUnion_le_card_mul s
            (fun v =>
              match v with
              | Sum.inl r => {r}
              | Sum.inr _ => ∅)
            1
            (by
              intro v _hv
              cases v <;> simp)
    _ = s.card := by omega

omit [Fintype F] [DecidableEq Aux] in
/-- If an active-read variable occurs in a support set, then its read code lies
in the projected read support. -/
theorem mem_readPartSupport_of_inl_mem
    {s : Finset (LinearActiveReadVar Read Aux)} {read : Read}
    (hread : Sum.inl read ∈ s) :
    read ∈ readPartSupport s := by
  unfold readPartSupport
  exact Finset.mem_biUnion.mpr ⟨Sum.inl read, hread, by simp⟩

end LinearActiveReadVar

omit [Fintype F] in
/-- The active read codes of an outer local reader that occur in the support of
its local-test equations or evaluators. DFKRS §4.5 only substitutes these
variables when forming `L ∘ M`; variables outside this finite support are
irrelevant to that composed local reader. -/
def outerReadUsed
    (R : ActiveReadTupleData D ADom Rand k Act Read Aux) (ω : Rand)
    (r : Read) : Prop :=
  (∃ L, L ∈ R.localTests ω ∧ Sum.inl r ∈ L.support) ∨
    ∃ i : Fin k, Sum.inl r ∈ (R.evaluators ω i).support

omit [Fintype F] in
/-- The finite set of active read codes touched by one sampled outer local
reader.  This is the bounded local tuple used by the paper §4.5 composition,
as opposed to the whole shared read alphabet. -/
def outerReadSupport
    (R : ActiveReadTupleData D ADom Rand k Act Read Aux) (ω : Rand) :
    Finset Read :=
  LinearActiveReadVar.readPartSupport (LinearForm.listSupport (R.localTests ω)) ∪
    (Finset.univ : Finset (Fin k)).biUnion fun i =>
      LinearActiveReadVar.readPartSupport ((R.evaluators ω i).support)

omit [Fintype F] [DecidableEq Act] in
/-- Every read code selected by `outerReadUsed` lies in the finite touched-read
support. -/
theorem mem_outerReadSupport_of_outerReadUsed
    (R : ActiveReadTupleData D ADom Rand k Act Read Aux) (ω : Rand)
    {read : Read} (hused : R.outerReadUsed ω read) :
    read ∈ R.outerReadSupport ω := by
  unfold outerReadUsed at hused
  unfold outerReadSupport
  rcases hused with ⟨L, hL, hread⟩ | ⟨i, hread⟩
  · exact Finset.mem_union_left _
      (LinearActiveReadVar.mem_readPartSupport_of_inl_mem
        (LinearForm.mem_listSupport_of_mem hL hread))
  · exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr
        ⟨i, by simp, LinearActiveReadVar.mem_readPartSupport_of_inl_mem hread⟩)

omit [Fintype F] [DecidableEq Act] in
/-- A bounded index for the finite touched-read support of one sampled local
reader, padded to a positive ambient width `max 1 B`. -/
noncomputable def boundedReadSupportIndex
    (R : ActiveReadTupleData D ADom Rand k Act Read Aux) (ω : Rand)
    {B : ℕ} (hB : (R.outerReadSupport ω).card ≤ B) :
    {read : Read // read ∈ R.outerReadSupport ω} → Fin (max 1 B) :=
  fun read =>
    let idx : Fin (Fintype.card (R.outerReadSupport ω)) :=
      Fintype.equivFin (R.outerReadSupport ω) read
    ⟨idx.1, by
      have hidx : idx.1 < (R.outerReadSupport ω).card := by
        simpa [Fintype.card_coe] using idx.2
      exact lt_of_lt_of_le hidx (hB.trans (Nat.le_max_right 1 B))⟩

omit [Fintype F] [DecidableEq Act] in
/-- The bounded index for reads satisfying `outerReadUsed`. -/
noncomputable def boundedReadIndex
    (R : ActiveReadTupleData D ADom Rand k Act Read Aux) (ω : Rand)
    {B : ℕ} (hB : (R.outerReadSupport ω).card ≤ B) :
    {read : Read // R.outerReadUsed ω read} → Fin (max 1 B) :=
  fun read =>
    R.boundedReadSupportIndex ω hB
      ⟨read.1, R.mem_outerReadSupport_of_outerReadUsed ω read.2⟩

omit [Fintype F] [DecidableEq Act] in
/-- The bounded tuple of active-domain points touched by one sampled local
reader, padded by the zero point outside the touched support. -/
noncomputable def boundedReadXs
    (R : ActiveReadTupleData D ADom Rand k Act Read Aux) (ω : Rand)
    {B : ℕ} (_hB : (R.outerReadSupport ω).card ≤ B) :
    Fin (max 1 B) → Fin ADom.dim → F :=
  fun idx =>
    if hidx : idx.1 < (R.outerReadSupport ω).card then
      R.readPoint
        ((Fintype.equivFin (R.outerReadSupport ω)).symm
          ⟨idx.1, by simpa [Fintype.card_coe] using hidx⟩).1
    else
      0

omit [Fintype F] [DecidableEq Act] in
/-- The bounded touched-read tuple reads back every active read used by the
sampled outer local reader. -/
theorem boundedReadXs_boundedReadIndex
    (R : ActiveReadTupleData D ADom Rand k Act Read Aux) (ω : Rand)
    {B : ℕ} (hB : (R.outerReadSupport ω).card ≤ B)
    (read : Read) (hused : R.outerReadUsed ω read) :
    R.boundedReadXs ω hB (R.boundedReadIndex ω hB ⟨read, hused⟩) =
      R.readPoint read := by
  have hidx_card :
      ((Fintype.equivFin (R.outerReadSupport ω)
          ⟨read, R.mem_outerReadSupport_of_outerReadUsed ω hused⟩).1 : ℕ) <
        (R.outerReadSupport ω).card := by
    simpa [Fintype.card_coe] using
      (Fintype.equivFin (R.outerReadSupport ω)
        ⟨read, R.mem_outerReadSupport_of_outerReadUsed ω hused⟩).2
  unfold boundedReadXs boundedReadIndex boundedReadSupportIndex
  dsimp
  split_ifs with hidx
  · simp
  · exact False.elim (hidx hidx_card)

omit [Fintype F] [DecidableEq Act] in
/-- The sampled outer local reader touches at most
`(test-count + tuple-width) * support-bound` active read codes. -/
theorem outerReadSupport_card_le
    (R : ActiveReadTupleData D ADom Rand k Act Read Aux) (ω : Rand)
    {testCount supportBound : ℕ}
    (hcount : (R.localTests ω).length ≤ testCount)
    (htests : ∀ L, L ∈ R.localTests ω → L.support.card ≤ supportBound)
    (hevals : ∀ i : Fin k, (R.evaluators ω i).support.card ≤ supportBound) :
    (R.outerReadSupport ω).card ≤ (testCount + k) * supportBound := by
  unfold outerReadSupport
  have htestUnion :
      (LinearActiveReadVar.readPartSupport
        (LinearForm.listSupport (R.localTests ω))).card ≤
        testCount * supportBound := by
    exact (LinearActiveReadVar.readPartSupport_card_le
      (LinearForm.listSupport (R.localTests ω))).trans
      ((LinearForm.listSupport_card_le_length_mul (R.localTests ω) htests).trans
        (Nat.mul_le_mul_right supportBound hcount))
  have hevalUnion :
      ((Finset.univ : Finset (Fin k)).biUnion fun i =>
        LinearActiveReadVar.readPartSupport ((R.evaluators ω i).support)).card ≤
        k * supportBound := by
    calc
      ((Finset.univ : Finset (Fin k)).biUnion fun i =>
          LinearActiveReadVar.readPartSupport ((R.evaluators ω i).support)).card
          ≤ (Finset.univ : Finset (Fin k)).card * supportBound := by
            exact Finset.card_biUnion_le_card_mul
              (Finset.univ : Finset (Fin k))
              (fun i =>
                LinearActiveReadVar.readPartSupport ((R.evaluators ω i).support))
              supportBound
              (fun i _hi =>
                (LinearActiveReadVar.readPartSupport_card_le
                  ((R.evaluators ω i).support)).trans (hevals i))
      _ = k * supportBound := by
            simp
  calc
    (LinearActiveReadVar.readPartSupport (LinearForm.listSupport (R.localTests ω)) ∪
        (Finset.univ : Finset (Fin k)).biUnion fun i =>
          LinearActiveReadVar.readPartSupport ((R.evaluators ω i).support)).card
        ≤ (LinearActiveReadVar.readPartSupport
              (LinearForm.listSupport (R.localTests ω))).card +
            ((Finset.univ : Finset (Fin k)).biUnion fun i =>
              LinearActiveReadVar.readPartSupport ((R.evaluators ω i).support)).card := by
          exact Finset.card_union_le _ _
    _ ≤ testCount * supportBound + k * supportBound := by
          exact Nat.add_le_add htestUnion hevalUnion
    _ = (testCount + k) * supportBound := by
          rw [Nat.add_mul]

omit [Fintype F] in
/-- Uniformize a local reader by padding its active-read tuple with every read
code in the finite read alphabet. This is the §4.5 uniformization step in which unused reads are
added with zero coefficients: the indexing is independent of the local-reader sample, while the
predicate `outerReadUsed` still records which entries the local reader reads. -/
noncomputable def fullReadIndex [Fintype Read]
    (R : ActiveReadTupleData D ADom Rand k Act Read Aux) (ω : Rand) :
    {r : Read // R.outerReadUsed ω r} → Fin (Fintype.card Read) :=
  fun r => Fintype.equivFin Read r.1

omit [Fintype F] in
/-- The padded tuple of active-domain points used with `fullReadIndex`. -/
noncomputable def fullReadXs [Fintype Read]
    (R : ActiveReadTupleData D ADom Rand k Act Read Aux) :
    Fin (Fintype.card Read) → Fin ADom.dim → F :=
  fun i => R.readPoint ((Fintype.equivFin Read).symm i)

omit [Fintype F] [DecidableEq Read] [DecidableEq Act] [DecidableEq Aux] in
/-- The padded read tuple reads back the point of every active read that
the sampled local reader uses. -/
theorem fullReadXs_fullReadIndex
    [Fintype Read]
    (R : ActiveReadTupleData D ADom Rand k Act Read Aux) (ω : Rand)
    (read : Read) (hused : R.outerReadUsed ω read) :
    R.fullReadXs (R.fullReadIndex ω ⟨read, hused⟩) = R.readPoint read := by
  simp [fullReadXs, fullReadIndex]

section Composition

variable {ADomIn : Domain F} {RandOut RandIn : Type} {t : ℕ}
variable {ActOut ReadOut AuxOut ActIn ReadIn AuxIn : Type}
variable [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
variable [DecidableEq ReadIn] [DecidableEq AuxIn]

omit [Fintype F] in
/-- Tag variables of the inner reader by the outer local-reader sample whose
Subspace-vs-Point (SP) reader generated them. This matches §4.5 domain incorporation: different
outer local readers receive disjoint copies of the newly generated representation variables. -/
def tagInnerVar (ω : RandOut) :
    LinearActiveReadVar ReadIn AuxIn →
      LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn))
  | Sum.inl r => Sum.inl (ω, r)
  | Sum.inr v => Sum.inr (Sum.inr (ω, v))

omit [Fintype F] in
/-- The tagged inclusion of one inner reader's variables into the composed
representation variable set. -/
def tagInnerVarEmbedding (ω : RandOut) :
    LinearActiveReadVar ReadIn AuxIn ↪
      LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) where
  toFun := tagInnerVar (AuxOut := AuxOut) ω
  inj' := by
    intro x y h
    cases x with
    | inl r =>
        cases y with
        | inl s =>
            simp [tagInnerVar] at h
            simp [h]
        | inr v =>
            simp [tagInnerVar] at h
    | inr v =>
        cases y with
        | inl s =>
            simp [tagInnerVar] at h
        | inr w =>
            simp [tagInnerVar] at h
            simp [h]

omit [Fintype F] in
/-- The §4.5 local substitution for one composed reader `L ∘ M`: active reads
of the outer local reader are replaced by the matching evaluator of the inner
reader, while outer auxiliary variables are kept as auxiliary variables of the
composed representation. Active reads outside the support of this outer local
reader are sent to zero; they do not affect any substituted local test or
evaluator because they are not in the relevant finite support. -/
noncomputable def composeActiveSubst
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (ω : RandOut) (η : RandIn) :
    LinearActiveReadVar ReadOut AuxOut →
      LinearForm F (LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)))
  | Sum.inl r =>
      by
        classical
        exact
          if h : R.outerReadUsed ω r then
            ((I ω).evaluators η (readIndex ω ⟨r, h⟩)).mapEmbedding
              (tagInnerVarEmbedding (AuxOut := AuxOut) ω)
          else
            LinearForm.constForm 0
  | Sum.inr v =>
      LinearForm.varForm (Sum.inr (Sum.inl v))

omit [Fintype F] in
/-- The composed assignment induced by a good base LDF in the §4.5
composition construction. -/
def composeActiveEncoding
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut) (f : LDF F D.dim D.lowerDeg) :
    LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F :=
  activeReadEncoding
    (fun q : RandOut × ReadIn => (q.1, (I q.1).readAct q.2))
    (fun q : RandOut × ReadIn => (I q.1).readPoint q.2)
    (fun q : RandOut × ActIn =>
      (I q.1).activeEncoding (R.activeEncoding f (outerAct q.1)) q.2)
    (fun v : AuxOut ⊕ (RandOut × AuxIn) =>
      match v with
      | Sum.inl u => R.auxEncoding f u
      | Sum.inr q => (I q.1).auxEncoding (R.activeEncoding f (outerAct q.1)) q.2)

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadOut]
  [DecidableEq AuxOut] [DecidableEq ReadIn] [DecidableEq AuxIn] in
/-- Inner-reader variables evaluate under the composed good assignment exactly
as they do under the inner reader's own encoding assignment. -/
theorem composeActiveEncoding_tagInnerVar
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut) (f : LDF F D.dim D.lowerDeg)
    (ω : RandOut) (v : LinearActiveReadVar ReadIn AuxIn) :
    composeActiveEncoding R I outerAct f
        ((tagInnerVarEmbedding (AuxOut := AuxOut) ω) v) =
      activeReadEncoding (I ω).readAct (I ω).readPoint
        ((I ω).activeEncoding (R.activeEncoding f (outerAct ω)))
        ((I ω).auxEncoding (R.activeEncoding f (outerAct ω))) v := by
  cases v <;> rfl

omit [Fintype F] [DecidableEq ReadOut] in
/-- Evaluation of an outer active read after §4.5 substitution under a good
composed assignment agrees with the outer reader's good active encoding. -/
theorem composeActiveSubst_eval_active
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    (f : LDF F D.dim D.lowerDeg) (ω : RandOut) (η : RandIn)
    (r : ReadOut) (hused : R.outerReadUsed ω r) :
    (composeActiveSubst R I readIndex ω η (Sum.inl r)).eval
        (composeActiveEncoding R I outerAct f) =
      activeReadEncoding R.readAct R.readPoint (R.activeEncoding f) (R.auxEncoding f)
        (Sum.inl r) := by
  simp only [composeActiveSubst]
  rw [dite_eq_left hused, LinearForm.mapEmbedding_eval]
  have hinner :=
    (I ω).encoding_evaluator (R.activeEncoding f (outerAct ω)) η
      (readIndex ω ⟨r, hused⟩)
  have hassign :
      (fun v =>
        composeActiveEncoding R I outerAct f
          ((tagInnerVarEmbedding (AuxOut := AuxOut) ω) v)) =
        activeReadEncoding (I ω).readAct (I ω).readPoint
          ((I ω).activeEncoding (R.activeEncoding f (outerAct ω)))
          ((I ω).auxEncoding (R.activeEncoding f (outerAct ω))) := by
    funext v
    exact composeActiveEncoding_tagInnerVar R I outerAct f ω v
  rw [hassign, hinner]
  rw [hreadPoint ω r hused, ← hreadAct ω r hused]
  rfl

omit [Fintype F] [DecidableEq ReadOut] in
/-- Evaluation of an outer auxiliary variable is unchanged by §4.5
substitution. -/
theorem composeActiveSubst_eval_aux
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (f : LDF F D.dim D.lowerDeg) (ω : RandOut) (η : RandIn) (v : AuxOut) :
    (composeActiveSubst R I readIndex ω η (Sum.inr v)).eval
        (composeActiveEncoding R I outerAct f) =
      activeReadEncoding R.readAct R.readPoint (R.activeEncoding f) (R.auxEncoding f)
        (Sum.inr v) := by
  simp [composeActiveSubst, composeActiveEncoding, activeReadEncoding]

omit [Fintype F] [DecidableEq ReadOut] in
/-- The outer-reader substitution used by §4.5 is correct on every variable in
an outer local-test support. -/
theorem composeActiveSubst_eval_of_localTest_support
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    (f : LDF F D.dim D.lowerDeg) (ω : RandOut) (η : RandIn)
    {L : LinearForm F (LinearActiveReadVar ReadOut AuxOut)}
    (hL : L ∈ R.localTests ω)
    {v : LinearActiveReadVar ReadOut AuxOut} (hv : v ∈ L.support) :
    (composeActiveSubst R I readIndex ω η v).eval
        (composeActiveEncoding R I outerAct f) =
      activeReadEncoding R.readAct R.readPoint (R.activeEncoding f) (R.auxEncoding f) v := by
  cases v with
  | inl r =>
      exact composeActiveSubst_eval_active R I outerAct readIndex hreadAct hreadPoint
        f ω η r (Or.inl ⟨L, hL, hv⟩)
  | inr v =>
      exact composeActiveSubst_eval_aux R I outerAct readIndex f ω η v

omit [Fintype F] [DecidableEq ReadOut] in
/-- The outer-reader substitution used by §4.5 is correct on every variable in
an outer evaluator support. -/
theorem composeActiveSubst_eval_of_evaluator_support
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    (f : LDF F D.dim D.lowerDeg) (ω : RandOut) (η : RandIn)
    (i : Fin k) {v : LinearActiveReadVar ReadOut AuxOut}
    (hv : v ∈ (R.evaluators ω i).support) :
    (composeActiveSubst R I readIndex ω η v).eval
        (composeActiveEncoding R I outerAct f) =
      activeReadEncoding R.readAct R.readPoint (R.activeEncoding f) (R.auxEncoding f) v := by
  cases v with
  | inl r =>
      exact composeActiveSubst_eval_active R I outerAct readIndex hreadAct hreadPoint
        f ω η r (Or.inr ⟨i, hv⟩)
  | inr v =>
      exact composeActiveSubst_eval_aux R I outerAct readIndex f ω η v

omit [Fintype F] in
/-- **DFKRS §4.5 local-reader composition.** Given an outer
restricted reader and, for each outer local-reader sample, an inner restricted
reader evaluating the active reads touched by that sample, construct the
composed restricted reader `L ∘ M`. Its local tests are the inner local tests followed by the
outer local tests with active reads substituted by inner evaluators. The proof fields are the
completeness checks of the paper: inner tests accept the inner encoding, and the substituted
outer tests and evaluators accept the composed encoding. -/
noncomputable def composeActive
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r) :
    ActiveReadTupleData D ADomIn (RandOut × RandIn) k
      (RandOut × ActIn) (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) where
  xs := R.xs
  readAct := fun q => (q.1, (I q.1).readAct q.2)
  readPoint := fun q => (I q.1).readPoint q.2
  readPoint_mem := by
    intro q
    exact (I q.1).readPoint_mem q.2
  domainVarAux := fun x => Sum.inl (R.domainVarAux x)
  localTests := fun ωη =>
    ((I ωη.1).localTests ωη.2).map
        (fun L => L.mapEmbedding (tagInnerVarEmbedding (AuxOut := AuxOut) ωη.1)) ++
      (R.localTests ωη.1).map
        (fun L => L.subst (composeActiveSubst R I readIndex ωη.1 ωη.2))
  evaluators := fun ωη i =>
    (R.evaluators ωη.1 i).subst (composeActiveSubst R I readIndex ωη.1 ωη.2)
  activeEncoding := fun f q =>
    (I q.1).activeEncoding (R.activeEncoding f (outerAct q.1)) q.2
  auxEncoding := fun f v =>
    match v with
    | Sum.inl u => R.auxEncoding f u
    | Sum.inr q => (I q.1).auxEncoding (R.activeEncoding f (outerAct q.1)) q.2
  encoding_domain := by
    intro f x
    exact R.encoding_domain f x
  encoding_accepts := by
    intro f ωη L hL
    rw [List.mem_append] at hL
    rcases hL with hinner | houter
    · rcases List.mem_map.mp hinner with ⟨L₀, hL₀, rfl⟩
      rw [LinearForm.mapEmbedding_eval]
      have hassign :
          (fun v =>
            activeReadEncoding
              (fun q : RandOut × ReadIn => (q.1, (I q.1).readAct q.2))
              (fun q : RandOut × ReadIn => (I q.1).readPoint q.2)
              (fun q : RandOut × ActIn =>
                (I q.1).activeEncoding (R.activeEncoding f (outerAct q.1)) q.2)
              (fun v : AuxOut ⊕ (RandOut × AuxIn) =>
                match v with
                | Sum.inl u => R.auxEncoding f u
                | Sum.inr q => (I q.1).auxEncoding
                    (R.activeEncoding f (outerAct q.1)) q.2)
              ((tagInnerVarEmbedding (AuxOut := AuxOut) ωη.1) v)) =
            activeReadEncoding (I ωη.1).readAct (I ωη.1).readPoint
              ((I ωη.1).activeEncoding (R.activeEncoding f (outerAct ωη.1)))
              ((I ωη.1).auxEncoding (R.activeEncoding f (outerAct ωη.1))) := by
        funext v
        exact composeActiveEncoding_tagInnerVar R I outerAct f ωη.1 v
      rw [hassign]
      exact (I ωη.1).encoding_accepts
        (R.activeEncoding f (outerAct ωη.1)) ωη.2 L₀ hL₀
    · rcases List.mem_map.mp houter with ⟨L₀, hL₀, rfl⟩
      rw [LinearForm.subst_eval]
      have hcongr :
          L₀.eval
              (fun v =>
                (composeActiveSubst R I readIndex ωη.1 ωη.2 v).eval
                  (activeReadEncoding
                    (fun q : RandOut × ReadIn => (q.1, (I q.1).readAct q.2))
                    (fun q : RandOut × ReadIn => (I q.1).readPoint q.2)
                    (fun q : RandOut × ActIn =>
                      (I q.1).activeEncoding (R.activeEncoding f (outerAct q.1)) q.2)
                    (fun v : AuxOut ⊕ (RandOut × AuxIn) =>
                      match v with
                      | Sum.inl u => R.auxEncoding f u
                      | Sum.inr q => (I q.1).auxEncoding
                          (R.activeEncoding f (outerAct q.1)) q.2))) =
            L₀.eval
              (activeReadEncoding R.readAct R.readPoint
                (R.activeEncoding f) (R.auxEncoding f)) := by
        apply LinearForm.eval_congr_on_support
        intro v hv
        exact composeActiveSubst_eval_of_localTest_support R I outerAct readIndex
          hreadAct hreadPoint f ωη.1 ωη.2 hL₀ hv
      rw [hcongr]
      exact R.encoding_accepts f ωη.1 L₀ hL₀
  encoding_evaluator := by
    intro f ωη i
    rw [LinearForm.subst_eval]
    have hcongr :
        (R.evaluators ωη.1 i).eval
            (fun v =>
              (composeActiveSubst R I readIndex ωη.1 ωη.2 v).eval
                (activeReadEncoding
                  (fun q : RandOut × ReadIn => (q.1, (I q.1).readAct q.2))
                  (fun q : RandOut × ReadIn => (I q.1).readPoint q.2)
                  (fun q : RandOut × ActIn =>
                    (I q.1).activeEncoding (R.activeEncoding f (outerAct q.1)) q.2)
                  (fun v : AuxOut ⊕ (RandOut × AuxIn) =>
                    match v with
                    | Sum.inl u => R.auxEncoding f u
                    | Sum.inr q => (I q.1).auxEncoding
                        (R.activeEncoding f (outerAct q.1)) q.2))) =
          (R.evaluators ωη.1 i).eval
            (activeReadEncoding R.readAct R.readPoint
              (R.activeEncoding f) (R.auxEncoding f)) := by
      apply LinearForm.eval_congr_on_support
      intro v hv
      exact composeActiveSubst_eval_of_evaluator_support R I outerAct readIndex
        hreadAct hreadPoint f ωη.1 ωη.2 i hv
    rw [hcongr]
    exact R.encoding_evaluator f ωη.1 i

omit [Fintype F] [DecidableEq ReadOut] in
/-- The §4.5 composition local-test list is exactly the inner local tests
followed by the substituted outer local tests, so its length is additive. -/
theorem composeActive_localTests_length
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    (ω : RandOut) (η : RandIn) :
    ((composeActive R I outerAct readIndex hreadAct hreadPoint).localTests
        (ω, η)).length =
      ((I ω).localTests η).length + (R.localTests ω).length := by
  simp [composeActive]

omit [Fintype F] [DecidableEq ReadOut] in
/-- Every single variable substitution used by §4.5 has support bounded by the
inner evaluator support bound (and by `1` for old auxiliary variables). -/
theorem composeActiveSubst_support_card_le
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (ω : RandOut) (η : RandIn) {substBound : ℕ}
    (hsubst_pos : 1 ≤ substBound)
    (hinnerEval : ∀ i : Fin t, ((I ω).evaluators η i).support.card ≤ substBound)
    (v : LinearActiveReadVar ReadOut AuxOut) :
    (composeActiveSubst R I readIndex ω η v).support.card ≤ substBound := by
  cases v with
  | inl r =>
      by_cases hused : R.outerReadUsed ω r
      · simp only [composeActiveSubst, hused, dite_eq_left]
        rw [Finset.card_map]
        exact hinnerEval (readIndex ω ⟨r, hused⟩)
      · simp [composeActiveSubst, hused, LinearForm.constForm]
  | inr v =>
      change 1 ≤ substBound
      exact hsubst_pos

omit [Fintype F] [DecidableEq ReadOut] in
/-- Support bookkeeping for one composed §4.5 local test: an inner local-test
keeps its support, while a substituted outer local-test grows by at most the
inner evaluator support factor. -/
theorem composeActive_localTest_support_card_le
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    {innerTestBound outerTestBound substBound : ℕ}
    (hsubst_pos : 1 ≤ substBound)
    (hinnerTest : ∀ (ω : RandOut) (η : RandIn)
      (L : LinearForm F (LinearActiveReadVar ReadIn AuxIn)),
        L ∈ (I ω).localTests η → L.support.card ≤ innerTestBound)
    (houterTest : ∀ (ω : RandOut)
      (L : LinearForm F (LinearActiveReadVar ReadOut AuxOut)),
        L ∈ R.localTests ω → L.support.card ≤ outerTestBound)
    (hinnerEval : ∀ (ω : RandOut) (η : RandIn) (i : Fin t),
      ((I ω).evaluators η i).support.card ≤ substBound)
    {ω : RandOut} {η : RandIn}
    {L : LinearForm F
      (LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)))}
    (hL : L ∈ (composeActive R I outerAct readIndex hreadAct hreadPoint).localTests
      (ω, η)) :
    L.support.card ≤ max innerTestBound (outerTestBound * substBound) := by
  change L ∈
    (((I ω).localTests η).map
        (fun L => L.mapEmbedding (tagInnerVarEmbedding (AuxOut := AuxOut) ω)) ++
      (R.localTests ω).map
        (fun L => L.subst (composeActiveSubst R I readIndex ω η))) at hL
  rw [List.mem_append] at hL
  rcases hL with hinner | houter
  · rcases List.mem_map.mp hinner with ⟨L₀, hL₀, rfl⟩
    rw [LinearForm.mapEmbedding_support_card]
    exact (hinnerTest ω η L₀ hL₀).trans (Nat.le_max_left _ _)
  · rcases List.mem_map.mp houter with ⟨L₀, hL₀, rfl⟩
    have hsubst :
        (L₀.subst (composeActiveSubst R I readIndex ω η)).support.card ≤
          L₀.support.card * substBound := by
      exact L₀.subst_support_card_le (composeActiveSubst R I readIndex ω η)
        (fun v _hv =>
          composeActiveSubst_support_card_le R I readIndex ω η
            hsubst_pos (hinnerEval ω η) v)
    exact hsubst.trans
      ((Nat.mul_le_mul_right substBound (houterTest ω L₀ hL₀)).trans
        (Nat.le_max_right _ _))

omit [Fintype F] [DecidableEq ReadOut] in
/-- Support bookkeeping for composed §4.5 evaluators: substituting outer active
reads by inner evaluators grows support by at most the inner evaluator support
factor. -/
theorem composeActive_evaluator_support_card_le
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    {outerEvalBound substBound : ℕ}
    (hsubst_pos : 1 ≤ substBound)
    (houterEval : ∀ (ω : RandOut) (i : Fin k),
      (R.evaluators ω i).support.card ≤ outerEvalBound)
    (hinnerEval : ∀ (ω : RandOut) (η : RandIn) (i : Fin t),
      ((I ω).evaluators η i).support.card ≤ substBound)
    (ω : RandOut) (η : RandIn) (i : Fin k) :
    ((composeActive R I outerAct readIndex hreadAct hreadPoint).evaluators
        (ω, η) i).support.card ≤ outerEvalBound * substBound := by
  change ((R.evaluators ω i).subst
      (composeActiveSubst R I readIndex ω η)).support.card ≤
    outerEvalBound * substBound
  have hsubst :
      ((R.evaluators ω i).subst
          (composeActiveSubst R I readIndex ω η)).support.card ≤
        (R.evaluators ω i).support.card * substBound := by
    exact (R.evaluators ω i).subst_support_card_le
      (composeActiveSubst R I readIndex ω η)
      (fun v _hv =>
        composeActiveSubst_support_card_le R I readIndex ω η
          hsubst_pos (hinnerEval ω η) v)
  exact hsubst.trans (Nat.mul_le_mul_right substBound (houterEval ω i))

omit [Fintype F] [DecidableEq ReadOut] in
/-- The assignment on outer representation variables induced by one composed
local reader: outer active reads are interpreted by the corresponding inner
evaluator, while old auxiliary variables are read directly. This is the formal
`A(G,g)`-style assignment used in the core part of Lemma 4.21. -/
def composeActiveOuterAssignment
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (ω : RandOut) (η : RandIn)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F) :
    LinearActiveReadVar ReadOut AuxOut → F :=
  fun v => (composeActiveSubst R I readIndex ω η v).eval A

omit [Fintype F] in
/-- The assignment on one inner reader's variables induced by the composed
representation assignment. -/
def composeActiveInnerAssignment
    (ω : RandOut)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F) :
    LinearActiveReadVar ReadIn AuxIn → F :=
  fun v => A ((tagInnerVarEmbedding (AuxOut := AuxOut) ω) v)

end Composition

omit [Fintype F] in
/-- View a restricted active-reader as an ordinary concrete tuple reader whose
representation variables are active reads plus auxiliaries. -/
def toActiveReader
    (R : ActiveReadTupleData D ADom Rand k Act Read Aux) :
    ConcreteTupleReader D Rand k where
  Var := LinearActiveReadVar Read Aux
  varDecidableEq := inferInstance
  xs := R.xs
  domainVar := fun x => LinearActiveReadVar.aux (Read := Read) (R.domainVarAux x)
  localTests := R.localTests
  evaluators := R.evaluators
  encoding := fun f =>
    activeReadEncoding R.readAct R.readPoint (R.activeEncoding f) (R.auxEncoding f)
  encoding_domain := by
    intro f x
    exact R.encoding_domain f x
  encoding_accepts := by
    intro f ω L hL
    exact R.encoding_accepts f ω L hL
  encoding_evaluator := by
    intro f ω i
    exact R.encoding_evaluator f ω i

section CompositionSemantics

variable {ADomIn : Domain F} {RandOut RandIn : Type} {t : ℕ}
variable {ActOut ReadOut AuxOut ActIn ReadIn AuxIn : Type}
variable [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
variable [DecidableEq ReadIn] [DecidableEq AuxIn]

omit [Fintype F] [DecidableEq ReadOut] in
/-- If a composed §4.5 local reader accepts, then the sampled inner reader
`M` accepts under the induced inner assignment. This is the peripheral-error
projection in Lemma 4.21. -/
theorem composeActive_inner_accepts_of_accepts
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    {ω : RandOut} {η : RandIn}
    {A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F}
    (hacc :
      ((composeActive R I outerAct readIndex hreadAct hreadPoint).toActiveReader).accepts
        (ω, η) A) :
    ((I ω).toActiveReader).accepts η
      (composeActiveInnerAssignment (AuxOut := AuxOut) ω A) := by
  intro L hL
  have hL' :
      L.mapEmbedding (tagInnerVarEmbedding (AuxOut := AuxOut) ω) ∈
        (composeActive R I outerAct readIndex hreadAct hreadPoint).localTests (ω, η) := by
    change L.mapEmbedding (tagInnerVarEmbedding (AuxOut := AuxOut) ω) ∈
      (((I ω).localTests η).map
          (fun L => L.mapEmbedding (tagInnerVarEmbedding (AuxOut := AuxOut) ω)) ++
        (R.localTests ω).map
          (fun L => L.subst (composeActiveSubst R I readIndex ω η)))
    rw [List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨L, hL, rfl⟩)
  have hzero := hacc (L.mapEmbedding (tagInnerVarEmbedding (AuxOut := AuxOut) ω)) hL'
  change L.eval (fun v => A ((tagInnerVarEmbedding (AuxOut := AuxOut) ω) v)) = 0
  exact (LinearForm.mapEmbedding_eval
    (tagInnerVarEmbedding (AuxOut := AuxOut) ω) L A).symm.trans hzero

omit [Fintype F] in
/-- If a composed §4.5 local reader accepts, then the outer reader `L`
accepts under the assignment obtained by substituting active reads with the
inner evaluators. This is the core-error projection used in Lemma 4.21. -/
theorem composeActive_outer_accepts_of_accepts
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    {ω : RandOut} {η : RandIn}
    {A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F}
    (hacc :
      ((composeActive R I outerAct readIndex hreadAct hreadPoint).toActiveReader).accepts
        (ω, η) A) :
    R.toActiveReader.accepts ω (composeActiveOuterAssignment R I readIndex ω η A) := by
  intro L hL
  have hL' :
      L.subst (composeActiveSubst R I readIndex ω η) ∈
        (composeActive R I outerAct readIndex hreadAct hreadPoint).localTests (ω, η) := by
    change L.subst (composeActiveSubst R I readIndex ω η) ∈
      (((I ω).localTests η).map
          (fun L => L.mapEmbedding (tagInnerVarEmbedding (AuxOut := AuxOut) ω)) ++
        (R.localTests ω).map
          (fun L => L.subst (composeActiveSubst R I readIndex ω η)))
    rw [List.mem_append]
    exact Or.inr (List.mem_map.mpr ⟨L, hL, rfl⟩)
  have hzero := hacc (L.subst (composeActiveSubst R I readIndex ω η)) hL'
  change L.eval (fun v => (composeActiveSubst R I readIndex ω η v).eval A) = 0
  exact (LinearForm.subst_eval L (composeActiveSubst R I readIndex ω η) A).symm.trans hzero

omit [Fintype F] in
/-- The composed evaluator is the outer evaluator evaluated under the induced
outer assignment. -/
theorem composeActive_evaluator_eq_outer
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    (ω : RandOut) (η : RandIn)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (i : Fin k) :
    ((composeActive R I outerAct readIndex hreadAct hreadPoint).toActiveReader).evaluator
        (ω, η) A i =
      R.toActiveReader.evaluator ω
        (composeActiveOuterAssignment R I readIndex ω η A) i := by
  simp [ConcreteTupleReader.evaluator, ActiveReadTupleData.toActiveReader,
    composeActive, LinearForm.subst_eval]
  change (R.evaluators ω i).eval
      (fun v => (composeActiveSubst R I readIndex ω η v).eval A) =
    (R.evaluators ω i).eval
      (fun v => (composeActiveSubst R I readIndex ω η v).eval A)
  rfl

omit [Fintype F] in
/-- The composed domain assignment agrees with the outer domain assignment
under the induced outer assignment. -/
theorem composeActive_domainAssignment_eq_outer
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    (ω : RandOut) (η : RandIn)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F) :
      ConcreteTupleReader.domainAssignment R.toActiveReader
        (composeActiveOuterAssignment R I readIndex ω η A) =
      ConcreteTupleReader.domainAssignment
        ((composeActive R I outerAct readIndex hreadAct hreadPoint).toActiveReader) A := by
  funext x
  simp [ConcreteTupleReader.domainAssignment, ActiveReadTupleData.toActiveReader,
    composeActiveOuterAssignment, composeActiveSubst, LinearActiveReadVar.aux,
    composeActive]

omit [Fintype F] in
/-- Core semantic projection for §4.5 composition: if the composed local reader
`L ∘ M` is `ρ`-erroneous, then the outer local reader `L` is `ρ`-erroneous
under the assignment obtained by substituting the touched active reads with the
inner evaluator values. This is the event-level part of Lemma 4.21 before the
paper's `A(G,g)` permissible-target counting is applied. -/
theorem composeActive_outer_isErroneous_of_composed_isErroneous
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    {ω : RandOut} {η : RandIn} {ρ : ℝ}
    {A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F}
    (herr :
      ConcreteTupleReader.isErroneous
        ((composeActive R I outerAct readIndex hreadAct hreadPoint).toActiveReader)
        (ω, η) ρ A) :
    R.toActiveReader.isErroneous ω ρ
      (composeActiveOuterAssignment R I readIndex ω η A) := by
  rcases herr with ⟨hacc, hbad⟩
  refine ⟨composeActive_outer_accepts_of_accepts R I outerAct readIndex
    hreadAct hreadPoint hacc, ?_⟩
  intro f hf
  have hf_composed :
      D.IsPermissible ρ
        (ConcreteTupleReader.domainAssignment
          ((composeActive R I outerAct readIndex hreadAct hreadPoint).toActiveReader) A) f := by
    rw [← composeActive_domainAssignment_eq_outer R I outerAct readIndex
      hreadAct hreadPoint ω η A]
    exact hf
  rcases hbad f hf_composed with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  intro houter
  apply hi
  rw [composeActive_evaluator_eq_outer R I outerAct readIndex hreadAct hreadPoint]
  simpa [ActiveReadTupleData.toActiveReader, composeActive] using houter

omit [Fintype F] [DecidableEq ReadOut] in
/-- Non-peripheral witness extraction for §4.5 composition. If `L ∘ M`
accepts and the sampled inner reader `M` is not `ρ₀`-erroneous, then some
`ρ₀`-permissible LDF on the old active domain matches all evaluator outputs of
`M`. This is the paper's `g` used to form the outer reassignment class
`A(G,g)`. -/
theorem composeActive_exists_inner_permissible_matching_of_not_isErroneous
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    {ω : RandOut} {η : RandIn} {ρ₀ : ℝ}
    {A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F}
    (hacc :
      ((composeActive R I outerAct readIndex hreadAct hreadPoint).toActiveReader).accepts
        (ω, η) A)
    (hnot :
      ¬ ConcreteTupleReader.isErroneous ((I ω).toActiveReader) η ρ₀
        (composeActiveInnerAssignment (AuxOut := AuxOut) ω A)) :
    ∃ g : LDF F ADom.dim ADom.upperDeg,
      ADom.IsPermissible ρ₀
          (ConcreteTupleReader.domainAssignment ((I ω).toActiveReader)
            (composeActiveInnerAssignment (AuxOut := AuxOut) ω A)) g ∧
        ∀ i : Fin t,
          ConcreteTupleReader.evaluator ((I ω).toActiveReader) η
              (composeActiveInnerAssignment (AuxOut := AuxOut) ω A) i =
            g.eval ((I ω).xs i) := by
  have hinnerAcc :
      ((I ω).toActiveReader).accepts η
        (composeActiveInnerAssignment (AuxOut := AuxOut) ω A) :=
    composeActive_inner_accepts_of_accepts R I outerAct readIndex
      hreadAct hreadPoint hacc
  by_contra hnone
  apply hnot
  refine ⟨hinnerAcc, ?_⟩
  intro g hg
  by_contra hnomismatch
  apply hnone
  refine ⟨g, hg, ?_⟩
  intro i
  by_contra hne
  exact hnomismatch ⟨i, hne⟩

end CompositionSemantics

omit [Fintype F] in
/-- Assignments allowed by Definition 4.1: every active domain is assigned an
upper-degree feasible LDF on the common active domain, while auxiliary variables
are arbitrary. -/
def ActiveAssignment
    (R : ActiveReadTupleData D ADom Rand k Act Read Aux)
    (A : LinearActiveReadVar Read Aux → F) : Prop :=
  ∃ (active : Act → LDF F ADom.dim ADom.upperDeg) (aux : Aux → F),
    ∀ v, A v = activeReadEncoding R.readAct R.readPoint active aux v

section CompositionActiveAssignments

variable {ADomIn : Domain F} {RandOut RandIn : Type} {t : ℕ}
variable {ActOut ReadOut AuxOut ActIn ReadIn AuxIn : Type}
variable [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
variable [DecidableEq ReadIn] [DecidableEq AuxIn]

omit [Fintype F] [DecidableEq ReadOut] in
/-- Active-feasible assignments to the composed §4.5 reader restrict to
active-feasible assignments for each sampled inner reader. This is the
peripheral side of Lemma 4.21: the inner SP reader can be tested under the
assignment induced from the composed representation. -/
theorem composeActiveInnerAssignment_activeAssignment
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    {A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F}
    (hA : (composeActive R I outerAct readIndex hreadAct hreadPoint).ActiveAssignment A)
    (ω : RandOut) :
    (I ω).ActiveAssignment (composeActiveInnerAssignment (AuxOut := AuxOut) ω A) := by
  rcases hA with ⟨active, aux, hval⟩
  refine ⟨fun a => active (ω, a), fun v => aux (Sum.inr (ω, v)), ?_⟩
  intro v
  cases v with
  | inl r =>
      change A (Sum.inl (ω, r)) =
        (active (ω, (I ω).readAct r)).eval ((I ω).readPoint r)
      exact hval (Sum.inl (ω, r))
  | inr v =>
      change A (Sum.inr (Sum.inr (ω, v))) = aux (Sum.inr (ω, v))
      exact hval (Sum.inr (Sum.inr (ω, v)))

end CompositionActiveAssignments

section CompositionReassignment

variable {ADomIn : Domain F} {RandOut RandIn : Type} {t : ℕ}
variable {ActOut ReadOut AuxOut ActIn ReadIn AuxIn : Type}
variable [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
variable [DecidableEq ReadIn] [DecidableEq AuxIn]

omit [Fintype F] in
/-- The paper's §4.5 reassignment class `A(G,g)`, with the active domain `G`
fixed.  This is the form used in the core counting argument: after grouping
outer local readers by their active domain, each permissible `g` gives one
active-feasible assignment to test against the original restricted reader. -/
noncomputable def composeActiveOuterTargetAssignmentForAct
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (G : ActOut)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (g : LDF F ADom.dim ADom.upperDeg) :
    LinearActiveReadVar ReadOut AuxOut → F := by
  classical
  exact fun
    | Sum.inl r => if R.readAct r = G then g.eval (R.readPoint r) else 0
    | Sum.inr v => A (Sum.inr (Sum.inl v))

omit [Fintype F] in
/-- The paper's §4.5 reassignment class `A(G,g)` for one outer local reader:
variables from the active domain `G = Dom?(L)` are interpreted by the target
LDF `g`; old auxiliary variables keep their composed assignment values; other
active domains are filled with the zero LDF. -/
noncomputable def composeActiveOuterTargetAssignment
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut) (ω : RandOut)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (g : LDF F ADom.dim ADom.upperDeg) :
    LinearActiveReadVar ReadOut AuxOut → F :=
  composeActiveOuterTargetAssignmentForAct R (outerAct ω) A g

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadOut]
  [DecidableEq AuxOut] [DecidableEq ReadIn] [DecidableEq AuxIn] in
/-- The paper's global §4.5 maximizer assignment. After choosing one LDF for
each active domain `G`, this assignment installs `chosen G` on that active
domain and keeps the old auxiliary values from the composed assignment `A`.

This is the formal object behind “Let `A` be the assignment obtained from
`A⁰` by assigning to each active domain `G` an LDF maximizing `α(G,g)`”. -/
noncomputable def composeActiveOuterChosenAssignment
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (chosen : ActOut → LDF F ADom.dim ADom.upperDeg) :
    LinearActiveReadVar ReadOut AuxOut → F
  | Sum.inl r => (chosen (R.readAct r)).eval (R.readPoint r)
  | Sum.inr v => A (Sum.inr (Sum.inl v))

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadOut]
  [DecidableEq AuxOut] [DecidableEq ReadIn] [DecidableEq AuxIn] in
@[simp]
theorem composeActiveOuterTargetAssignmentForAct_apply_inl
    [DecidableEq ActOut]
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (G : ActOut)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (g : LDF F ADom.dim ADom.upperDeg) (r : ReadOut) :
    composeActiveOuterTargetAssignmentForAct R G A g (Sum.inl r) =
      if R.readAct r = G then g.eval (R.readPoint r) else 0 := by
  classical
  simp [composeActiveOuterTargetAssignmentForAct]

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadOut]
  [DecidableEq AuxOut] [DecidableEq ReadIn] [DecidableEq AuxIn] in
@[simp]
theorem composeActiveOuterTargetAssignmentForAct_apply_inr
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (G : ActOut)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (g : LDF F ADom.dim ADom.upperDeg) (v : AuxOut) :
    composeActiveOuterTargetAssignmentForAct R G A g (Sum.inr v) =
      A (Sum.inr (Sum.inl v)) := by
  rfl

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadOut]
  [DecidableEq AuxOut] [DecidableEq ReadIn] [DecidableEq AuxIn] in
@[simp]
theorem composeActiveOuterChosenAssignment_apply_inl
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (chosen : ActOut → LDF F ADom.dim ADom.upperDeg) (r : ReadOut) :
    composeActiveOuterChosenAssignment R A chosen (Sum.inl r) =
      (chosen (R.readAct r)).eval (R.readPoint r) := by
  rfl

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadOut]
  [DecidableEq AuxOut] [DecidableEq ReadIn] [DecidableEq AuxIn] in
@[simp]
theorem composeActiveOuterChosenAssignment_apply_inr
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (chosen : ActOut → LDF F ADom.dim ADom.upperDeg) (v : AuxOut) :
    composeActiveOuterChosenAssignment R A chosen (Sum.inr v) =
      A (Sum.inr (Sum.inl v)) := by
  rfl

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadOut]
  [DecidableEq AuxOut] [DecidableEq ReadIn] [DecidableEq AuxIn] in
/-- The fixed-domain reassignment `A(G,g)` is active-feasible for the outer
restricted reader. -/
theorem composeActiveOuterTargetAssignmentForAct_activeAssignment
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (G : ActOut)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (g : LDF F ADom.dim ADom.upperDeg) :
    R.ActiveAssignment (composeActiveOuterTargetAssignmentForAct R G A g) := by
  classical
  refine ⟨fun a => if a = G then g else LDF.zero ADom.dim ADom.upperDeg,
    fun v => A (Sum.inr (Sum.inl v)), ?_⟩
  intro v
  cases v with
  | inl r =>
      by_cases h : R.readAct r = G
      · simp [composeActiveOuterTargetAssignmentForAct, activeReadEncoding, h]
      · simp [composeActiveOuterTargetAssignmentForAct, activeReadEncoding, h]
  | inr v =>
      simp [composeActiveOuterTargetAssignmentForAct, activeReadEncoding]

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadOut]
  [DecidableEq AuxOut] [DecidableEq ReadIn] [DecidableEq AuxIn] in
/-- The global maximizer assignment is active-feasible for the original
restricted reader. -/
theorem composeActiveOuterChosenAssignment_activeAssignment
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (chosen : ActOut → LDF F ADom.dim ADom.upperDeg) :
    R.ActiveAssignment (composeActiveOuterChosenAssignment R A chosen) := by
  refine ⟨chosen, fun v => A (Sum.inr (Sum.inl v)), ?_⟩
  intro v
  cases v with
  | inl r =>
      simp [composeActiveOuterChosenAssignment, activeReadEncoding]
  | inr v =>
      simp [composeActiveOuterChosenAssignment, activeReadEncoding]

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadOut]
  [DecidableEq AuxOut] [DecidableEq ReadIn] [DecidableEq AuxIn] in
/-- The reassignment `A(G,g)` is active-feasible for the outer
restricted reader. This is the formal version of the paper's reassignment
family used in the core part of Lemma 4.21. -/
theorem composeActiveOuterTargetAssignment_activeAssignment
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut) (ω : RandOut)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (g : LDF F ADom.dim ADom.upperDeg) :
    R.ActiveAssignment (composeActiveOuterTargetAssignment R outerAct ω A g) := by
  exact composeActiveOuterTargetAssignmentForAct_activeAssignment R (outerAct ω) A g

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadOut]
  [DecidableEq AuxOut] [DecidableEq ReadIn] [DecidableEq AuxIn] in
/-- On active reads touched by the sampled outer local reader, the global
maximizer assignment agrees with the fiberwise reassignment for
`G = outerAct ω`. This uses the paper condition that a local reader sees active
variables only from its own active domain. -/
theorem composeActiveOuterChosenAssignment_eq_target_of_outerReadUsed
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    {ω : RandOut}
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (chosen : ActOut → LDF F ADom.dim ADom.upperDeg)
    (r : ReadOut) (hused : R.outerReadUsed ω r) :
    composeActiveOuterChosenAssignment R A chosen (Sum.inl r) =
      composeActiveOuterTargetAssignmentForAct R (outerAct ω) A
        (chosen (outerAct ω)) (Sum.inl r) := by
  classical
  simp [composeActiveOuterChosenAssignment, composeActiveOuterTargetAssignmentForAct,
    hreadAct ω r hused]

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadOut]
  [DecidableEq AuxOut] [DecidableEq ReadIn] [DecidableEq AuxIn] in
/-- The global maximizer assignment and the fiberwise reassignment agree on
old auxiliary variables. -/
theorem composeActiveOuterChosenAssignment_eq_target_aux
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut) (ω : RandOut)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (chosen : ActOut → LDF F ADom.dim ADom.upperDeg) (v : AuxOut) :
    composeActiveOuterChosenAssignment R A chosen (Sum.inr v) =
      composeActiveOuterTargetAssignmentForAct R (outerAct ω) A
        (chosen (outerAct ω)) (Sum.inr v) := by
  simp [composeActiveOuterChosenAssignment, composeActiveOuterTargetAssignmentForAct]

omit [Fintype F] [DecidableEq ReadOut] in
/-- On an active read touched by the outer local reader, the raw substituted
assignment and the global `A(G,g)` reassignment agree whenever the inner
evaluator tuple is represented by `g`. -/
theorem composeActiveOuterAssignment_eq_target_of_outerReadUsed
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    {ω : RandOut} {η : RandIn}
    {A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F}
    (g : LDF F ADom.dim ADom.upperDeg)
    (hmatch :
      ∀ i : Fin t,
        ConcreteTupleReader.evaluator ((I ω).toActiveReader) η
            (composeActiveInnerAssignment (AuxOut := AuxOut) ω A) i =
          g.eval ((I ω).xs i))
    (r : ReadOut) (hused : R.outerReadUsed ω r) :
    composeActiveOuterAssignment R I readIndex ω η A (Sum.inl r) =
      composeActiveOuterTargetAssignment R outerAct ω A g (Sum.inl r) := by
  classical
  have hidx := hmatch (readIndex ω ⟨r, hused⟩)
  simp [composeActiveOuterAssignment, composeActiveSubst, hused,
    LinearForm.mapEmbedding_eval, composeActiveOuterTargetAssignment,
    composeActiveOuterTargetAssignmentForAct,
    hreadAct ω r hused, hreadPoint ω r hused,
    ConcreteTupleReader.evaluator, ActiveReadTupleData.toActiveReader] at hidx ⊢
  exact hidx

omit [Fintype F] [DecidableEq ReadOut] in
/-- The raw substituted assignment and the global `A(G,g)` reassignment agree
on old auxiliary variables. -/
theorem composeActiveOuterAssignment_eq_target_aux
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (ω : RandOut) (η : RandIn)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (g : LDF F ADom.dim ADom.upperDeg) (v : AuxOut) :
    composeActiveOuterAssignment R I readIndex ω η A (Sum.inr v) =
      composeActiveOuterTargetAssignment R outerAct ω A g (Sum.inr v) := by
  classical
  simp [composeActiveOuterAssignment, composeActiveSubst,
    composeActiveOuterTargetAssignment, composeActiveOuterTargetAssignmentForAct]

end CompositionReassignment

section CompositionTargetError

variable {ADomIn : Domain F} {RandOut RandIn : Type} {t : ℕ}
variable {ActOut ReadOut AuxOut ActIn ReadIn AuxIn : Type}
variable [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
variable [DecidableEq ReadIn] [DecidableEq AuxIn]

omit [Fintype F] in
/-- Core-error transport to the paper's `A(G,g)` reassignment. If the
composed local reader is `ρ`-erroneous and the inner evaluator tuple is
represented by `g`, then the outer local reader is `ρ`-erroneous under the
active-feasible reassignment that installs `g` on `Dom?(L)`. -/
theorem composeActive_outer_target_isErroneous_of_composed_isErroneous_of_inner_matching
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    {ω : RandOut} {η : RandIn} {ρ : ℝ}
    {A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F}
    (herr :
      ConcreteTupleReader.isErroneous
        ((composeActive R I outerAct readIndex hreadAct hreadPoint).toActiveReader)
        (ω, η) ρ A)
    (g : LDF F ADom.dim ADom.upperDeg)
    (hmatch :
      ∀ i : Fin t,
        ConcreteTupleReader.evaluator ((I ω).toActiveReader) η
            (composeActiveInnerAssignment (AuxOut := AuxOut) ω A) i =
          g.eval ((I ω).xs i)) :
    R.toActiveReader.isErroneous ω ρ
      (composeActiveOuterTargetAssignment R outerAct ω A g) := by
  let raw := composeActiveOuterAssignment R I readIndex ω η A
  let target := composeActiveOuterTargetAssignment R outerAct ω A g
  have hrawErr :
      R.toActiveReader.isErroneous ω ρ raw :=
    composeActive_outer_isErroneous_of_composed_isErroneous R I outerAct
      readIndex hreadAct hreadPoint herr
  rcases hrawErr with ⟨hrawAcc, hrawBad⟩
  have htest_eval :
      ∀ L ∈ R.localTests ω, L.eval target = L.eval raw := by
    intro L hL
    apply LinearForm.eval_congr_on_support
    intro v hv
    cases v with
    | inl r =>
        exact (composeActiveOuterAssignment_eq_target_of_outerReadUsed R I
          outerAct readIndex hreadAct hreadPoint g hmatch r
          (Or.inl ⟨L, hL, hv⟩)).symm
    | inr v =>
        exact (composeActiveOuterAssignment_eq_target_aux R I outerAct
          readIndex ω η A g v).symm
  have heval_eval :
      ∀ i : Fin k,
        R.toActiveReader.evaluator ω target i =
          R.toActiveReader.evaluator ω raw i := by
    intro i
    apply LinearForm.eval_congr_on_support
    intro v hv
    cases v with
    | inl r =>
        exact (composeActiveOuterAssignment_eq_target_of_outerReadUsed R I
          outerAct readIndex hreadAct hreadPoint g hmatch r
          (Or.inr ⟨i, hv⟩)).symm
    | inr v =>
        exact (composeActiveOuterAssignment_eq_target_aux R I outerAct
          readIndex ω η A g v).symm
  have hdomain :
      ConcreteTupleReader.domainAssignment R.toActiveReader raw =
        ConcreteTupleReader.domainAssignment R.toActiveReader target := by
    funext x
    simp [raw, target, ConcreteTupleReader.domainAssignment,
      ActiveReadTupleData.toActiveReader, composeActiveOuterAssignment,
      composeActiveSubst, composeActiveOuterTargetAssignment,
      LinearActiveReadVar.aux]
  refine ⟨?_, ?_⟩
  · intro L hL
    change L.eval target = 0
    exact (htest_eval L hL).trans (hrawAcc L hL)
  · intro f hf
    have hf_raw :
        D.IsPermissible ρ
          (ConcreteTupleReader.domainAssignment R.toActiveReader raw) f := by
      rwa [hdomain]
    rcases hrawBad f hf_raw with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    intro htarget
    apply hi
    rw [← heval_eval i]
    exact htarget

omit [Fintype F] in
/-- The core case of Lemma 4.21 for one sample. If the composed local reader is `ρ`-erroneous
and the sampled inner reader is not `ρ₀`-erroneous, there is a `ρ₀`-permissible LDF `g` on the
old active domain such that the reassignment `A(G,g)` is active-feasible and makes the outer
local reader `ρ`-erroneous. -/
theorem composeActive_exists_outer_target_isErroneous_of_core_composed_isErroneous
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    {ω : RandOut} {η : RandIn} {ρ ρ₀ : ℝ}
    {A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F}
    (herr :
      ConcreteTupleReader.isErroneous
        ((composeActive R I outerAct readIndex hreadAct hreadPoint).toActiveReader)
        (ω, η) ρ A)
    (hnotInner :
      ¬ ConcreteTupleReader.isErroneous ((I ω).toActiveReader) η ρ₀
        (composeActiveInnerAssignment (AuxOut := AuxOut) ω A)) :
    ∃ g : LDF F ADom.dim ADom.upperDeg,
      ADom.IsPermissible ρ₀
          (ConcreteTupleReader.domainAssignment ((I ω).toActiveReader)
            (composeActiveInnerAssignment (AuxOut := AuxOut) ω A)) g ∧
        R.ActiveAssignment (composeActiveOuterTargetAssignment R outerAct ω A g) ∧
        R.toActiveReader.isErroneous ω ρ
          (composeActiveOuterTargetAssignment R outerAct ω A g) := by
  rcases herr with ⟨hacc, hbad⟩
  rcases composeActive_exists_inner_permissible_matching_of_not_isErroneous
      R I outerAct readIndex hreadAct hreadPoint hacc hnotInner with
    ⟨g, hg_perm, hg_match⟩
  refine ⟨g, hg_perm,
    composeActiveOuterTargetAssignment_activeAssignment R outerAct ω A g, ?_⟩
  exact
    composeActive_outer_target_isErroneous_of_composed_isErroneous_of_inner_matching
      R I outerAct readIndex hreadAct hreadPoint ⟨hacc, hbad⟩ g hg_match

omit [Fintype F] in
/-- Event-level peripheral/core split for the §4.5 composed reader.
Every erroneous composed sample is either peripheral, meaning the sampled
inner reader is already `ρ₀`-erroneous, or core, meaning it supplies a
`ρ₀`-permissible LDF `g` that makes the outer sampled reader erroneous under
the paper reassignment `A(G,g)`. -/
theorem composeActive_isErroneous_imp_peripheral_or_outer_target
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    {ω : RandOut} {η : RandIn} {ρ ρ₀ : ℝ}
    {A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F}
    (herr :
      ConcreteTupleReader.isErroneous
        ((composeActive R I outerAct readIndex hreadAct hreadPoint).toActiveReader)
        (ω, η) ρ A) :
    ConcreteTupleReader.isErroneous ((I ω).toActiveReader) η ρ₀
        (composeActiveInnerAssignment (AuxOut := AuxOut) ω A) ∨
      ∃ g : LDF F ADom.dim ADom.upperDeg,
        ADom.IsPermissible ρ₀
            (ConcreteTupleReader.domainAssignment ((I ω).toActiveReader)
              (composeActiveInnerAssignment (AuxOut := AuxOut) ω A)) g ∧
          R.toActiveReader.isErroneous ω ρ
            (composeActiveOuterTargetAssignment R outerAct ω A g) := by
  by_cases hinner :
      ConcreteTupleReader.isErroneous ((I ω).toActiveReader) η ρ₀
        (composeActiveInnerAssignment (AuxOut := AuxOut) ω A)
  · exact Or.inl hinner
  · right
    rcases composeActive_exists_outer_target_isErroneous_of_core_composed_isErroneous
        R I outerAct readIndex hreadAct hreadPoint herr hinner with
      ⟨g, hgperm, _hactive, herrOuter⟩
    exact ⟨g, hgperm, herrOuter⟩

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadIn]
  [DecidableEq AuxIn] in
/-- The fiberwise chosen event for the sampled active domain is a subevent of
the erroneous event under the single global maximizer assignment. This is the
formal version of the paper's observation that all assignments in `A(G,g)` are
identical on the variables of a local reader whose active domain is `G`. -/
theorem composeActive_outer_chosen_isErroneous_of_target_isErroneous
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    {ω : RandOut} {ρ : ℝ}
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (chosen : ActOut → LDF F ADom.dim ADom.upperDeg)
    (herr :
      R.toActiveReader.isErroneous ω ρ
        (composeActiveOuterTargetAssignmentForAct R (outerAct ω) A
          (chosen (outerAct ω)))) :
    R.toActiveReader.isErroneous ω ρ
      (composeActiveOuterChosenAssignment R A chosen) := by
  let target :=
    composeActiveOuterTargetAssignmentForAct R (outerAct ω) A
      (chosen (outerAct ω))
  let global := composeActiveOuterChosenAssignment R A chosen
  rcases herr with ⟨htargetAcc, htargetBad⟩
  have htest_eval :
      ∀ L ∈ R.localTests ω, L.eval global = L.eval target := by
    intro L hL
    apply LinearForm.eval_congr_on_support
    intro v hv
    cases v with
    | inl r =>
        exact composeActiveOuterChosenAssignment_eq_target_of_outerReadUsed
          R outerAct hreadAct A chosen r (Or.inl ⟨L, hL, hv⟩)
    | inr v =>
        exact composeActiveOuterChosenAssignment_eq_target_aux
          R outerAct ω A chosen v
  have heval_eval :
      ∀ i : Fin k,
        R.toActiveReader.evaluator ω global i =
          R.toActiveReader.evaluator ω target i := by
    intro i
    apply LinearForm.eval_congr_on_support
    intro v hv
    cases v with
    | inl r =>
        exact composeActiveOuterChosenAssignment_eq_target_of_outerReadUsed
          R outerAct hreadAct A chosen r (Or.inr ⟨i, hv⟩)
    | inr v =>
        exact composeActiveOuterChosenAssignment_eq_target_aux
          R outerAct ω A chosen v
  have hdomain :
      ConcreteTupleReader.domainAssignment R.toActiveReader target =
        ConcreteTupleReader.domainAssignment R.toActiveReader global := by
    funext x
    simp [target, global, ConcreteTupleReader.domainAssignment,
      ActiveReadTupleData.toActiveReader, LinearActiveReadVar.aux]
  refine ⟨?_, ?_⟩
  · intro L hL
    change L.eval global = 0
    exact (htest_eval L hL).trans (htargetAcc L hL)
  · intro f hf
    have hf_target :
        D.IsPermissible ρ
          (ConcreteTupleReader.domainAssignment R.toActiveReader target) f := by
      rwa [hdomain]
    rcases htargetBad f hf_target with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    intro hglobal
    apply hi
    rw [← heval_eval i]
    exact hglobal

end CompositionTargetError

omit [Fintype F] in
/-- Restricted `(ρ, ε)`-soundness, as in DFKRS Definition 4.1: for every active-feasible
assignment, at most an `ε` fraction of local readers are `ρ`-erroneous. -/
def ActiveSound [Fintype Rand]
    (R : ActiveReadTupleData D ADom Rand k Act Read Aux) (ρ ε : ℝ) : Prop :=
  ∀ A : LinearActiveReadVar Read Aux → F,
    R.ActiveAssignment A →
      Probability.eventProb (fun ω => R.toActiveReader.isErroneous ω ρ A) ≤ ε

section ActiveSoundFiniteWitness

omit [Fintype F] [DecidableEq Act] in
/-- Finite-witness core union bound for restricted active soundness. If every
sample in `Core` is erroneous for one active-feasible assignment chosen from a
finite target list, then the core mass is at most `#targets * ε`.

This is the counting step used in DFKRS Lemma 4.21 after fixing an
active domain `G`: the target list is the finite family of `ρ'`-permissible
LDFs, and each target supplies one paper assignment `A(G,g)`. -/
theorem activeSound_eventProb_core_le_card_mul
    [Fintype Rand]
    (R : ActiveReadTupleData D ADom Rand k Act Read Aux)
    {ρ ε : ℝ} (hsound : R.ActiveSound ρ ε)
    (targets : Finset (LDF F ADom.dim ADom.upperDeg))
    (assignmentOf : LDF F ADom.dim ADom.upperDeg →
      LinearActiveReadVar Read Aux → F)
    (hassign : ∀ g, g ∈ targets → R.ActiveAssignment (assignmentOf g))
    (Core : Rand → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g, g ∈ targets ∧ R.toActiveReader.isErroneous ω ρ (assignmentOf g)) :
    Probability.eventProb Core ≤ (targets.card : ℝ) * ε := by
  classical
  let Witness := {g : LDF F ADom.dim ADom.upperDeg // g ∈ targets}
  have hmono :
      ∀ ω, Core ω →
        ∃ w : Witness,
          R.toActiveReader.isErroneous ω ρ (assignmentOf w.1) := by
    intro ω hω
    rcases hCore ω hω with ⟨g, hgmem, herr⟩
    exact ⟨⟨g, hgmem⟩, herr⟩
  calc
    Probability.eventProb Core
        ≤ Probability.eventProb
            (fun ω => ∃ w : Witness,
              R.toActiveReader.isErroneous ω ρ (assignmentOf w.1)) :=
          Probability.eventProb_mono hmono
    _ ≤ (Fintype.card Witness : ℝ) * ε := by
          exact DHK.eventProb_exists_le_card_mul
            (fun w : Witness => fun ω =>
              R.toActiveReader.isErroneous ω ρ (assignmentOf w.1))
            (by
              intro w
              exact hsound (assignmentOf w.1) (hassign w.1 w.2))
    _ = (targets.card : ℝ) * ε := by
          have hcard : Fintype.card Witness = targets.card := by
            simp [Witness]
          rw [hcard]

end ActiveSoundFiniteWitness

section CompositionPeripheralSoundness

variable {ADomIn : Domain F} {RandOut RandIn : Type} {t : ℕ}
variable {ActOut ReadOut AuxOut ActIn ReadIn AuxIn : Type}
variable [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
variable [DecidableEq ReadIn] [DecidableEq AuxIn]

omit [Fintype F] [DecidableEq ReadOut] in
/-- Inner active soundness bounds the peripheral-error fiber for a composed
active-feasible assignment. -/
theorem composeActive_peripheral_fiber_eventProb_le_of_innerActiveSound
    [Fintype RandIn]
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    {ρ₀ εp : ℝ}
    (hinnerSound : ∀ ω : RandOut, (I ω).ActiveSound ρ₀ εp)
    {A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F}
    (hA : (composeActive R I outerAct readIndex hreadAct hreadPoint).ActiveAssignment A)
    (ω : RandOut) :
    Probability.eventProb
        (fun η : RandIn =>
          ((I ω).toActiveReader).isErroneous η ρ₀
            (composeActiveInnerAssignment (AuxOut := AuxOut) ω A)) ≤
      εp := by
  exact hinnerSound ω
    (composeActiveInnerAssignment (AuxOut := AuxOut) ω A)
    (composeActiveInnerAssignment_activeAssignment R I outerAct readIndex
      hreadAct hreadPoint hA ω)

omit [Fintype F] [DecidableEq ReadOut] in
/-- Product-form peripheral bound for §4.5 composition. If every inner reader
has restricted soundness at `(ρ₀, εp)`, then the total peripheral mass in the
composed product sampler is at most `εp`. -/
theorem composeActive_peripheral_eventProb_le_of_innerActiveSound
    [Fintype RandOut] [Fintype RandIn] [Nonempty RandOut] [Nonempty RandIn]
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    {ρ₀ εp : ℝ}
    (hinnerSound : ∀ ω : RandOut, (I ω).ActiveSound ρ₀ εp)
    {A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F}
    (hA : (composeActive R I outerAct readIndex hreadAct hreadPoint).ActiveAssignment A) :
    Probability.eventProb
        (fun sample : RandOut × RandIn =>
          ((I sample.1).toActiveReader).isErroneous sample.2 ρ₀
            (composeActiveInnerAssignment (AuxOut := AuxOut) sample.1 A)) ≤
      εp := by
  exact Probability.eventProb_prod_le_of_right_fiber_bound
    (fun sample : RandOut × RandIn =>
      ((I sample.1).toActiveReader).isErroneous sample.2 ρ₀
        (composeActiveInnerAssignment (AuxOut := AuxOut) sample.1 A))
    (fun ω =>
      composeActive_peripheral_fiber_eventProb_le_of_innerActiveSound
        R I outerAct readIndex hreadAct hreadPoint hinnerSound hA ω)

end CompositionPeripheralSoundness

section CompositionCoreCounting

variable {RandOut RandIn : Type}
variable {ActOut ReadOut AuxOut ReadIn AuxIn : Type}
variable [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
variable [DecidableEq ReadIn] [DecidableEq AuxIn]

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadIn]
  [DecidableEq AuxIn] in
/-- Fixed-active-domain core union bound for the §4.5 composition procedure.
For a fixed old active domain `G`, if each sample in `Core` is erroneous under
one of the paper assignments `A(G,g)` from a finite target list, then restricted
soundness of the original reader bounds the mass of `Core` by
`#targets * ε`.

This is the formal α(G,g)-to-γ(G) counting step in Lemma 4.21 before applying
the permissible-list cardinality bound. -/
theorem composeActiveOuterTargetForAct_eventProb_core_le_card_mul
    [Fintype RandOut]
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    {ρ ε : ℝ} (hsound : R.ActiveSound ρ ε)
    (G : ActOut)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (targets : Finset (LDF F ADom.dim ADom.upperDeg))
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g, g ∈ targets ∧
        R.toActiveReader.isErroneous ω ρ
          (composeActiveOuterTargetAssignmentForAct R G A g)) :
    Probability.eventProb Core ≤ (targets.card : ℝ) * ε := by
  exact activeSound_eventProb_core_le_card_mul R hsound targets
    (fun g => composeActiveOuterTargetAssignmentForAct R G A g)
    (fun g _hg => composeActiveOuterTargetAssignmentForAct_activeAssignment R G A g)
    Core hCore

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadIn]
  [DecidableEq AuxIn] in
/-- Core-event decomposition over old active domains and permissible targets.
This is the paper's γ(G) union before taking maxima: a core sample with active
domain `outerAct ω` is covered by one event indexed by `(G,g)`, namely
`G = outerAct ω` and `ω` is erroneous under the paper assignment `A(G,g)`.

The bound is a sum over the dependent pairs `(G, g)` rather than `#Act` times a maximum, so that
one maximizing `g` per `G` can be taken afterwards
(`exists_composeActive_core_eventProb_le_chosen_card_sum`) without an extra factor `#Act`. -/
theorem composeActive_core_eventProb_le_sigma_target_sum
    [Fintype RandOut] [Fintype ActOut]
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ : ℝ}
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (targets : ActOut → Finset (LDF F ADom.dim ADom.upperDeg))
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g, g ∈ targets (outerAct ω) ∧
        R.toActiveReader.isErroneous ω ρ
          (composeActiveOuterTargetAssignmentForAct R (outerAct ω) A g)) :
    Probability.eventProb Core ≤
      ∑ item : Σ G : ActOut, {g : LDF F ADom.dim ADom.upperDeg // g ∈ targets G},
        Probability.eventProb
          (fun ω =>
            outerAct ω = item.1 ∧
              R.toActiveReader.isErroneous ω ρ
                (composeActiveOuterTargetAssignmentForAct R item.1 A item.2.1)) := by
  classical
  let E :
      (Σ G : ActOut, {g : LDF F ADom.dim ADom.upperDeg // g ∈ targets G}) →
        RandOut → Prop :=
    fun item ω =>
      outerAct ω = item.1 ∧
        R.toActiveReader.isErroneous ω ρ
          (composeActiveOuterTargetAssignmentForAct R item.1 A item.2.1)
  have hmono :
      ∀ ω, Core ω → ∃ item, E item ω := by
    intro ω hω
    rcases hCore ω hω with ⟨g, hgmem, herr⟩
    refine ⟨⟨outerAct ω, ⟨g, hgmem⟩⟩, ?_⟩
    exact ⟨rfl, herr⟩
  calc
    Probability.eventProb Core
        ≤ Probability.eventProb (fun ω => ∃ item, E item ω) :=
          Probability.eventProb_mono hmono
    _ ≤ ∑ item, Probability.eventProb (E item) :=
          Probability.eventProb_exists_le_sum E

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadIn]
  [DecidableEq AuxIn] in
/-- Finite maximizers for the paper's α(G,g) quantities. For each old active
domain `G`, choose a target whose erroneous mass is maximal among the finite
target list; if the list is empty, choose the zero LDF. -/
theorem exists_composeActive_target_event_maximizers
    [Fintype RandOut] [Fintype ActOut]
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ : ℝ}
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (targets : ActOut → Finset (LDF F ADom.dim ADom.upperDeg)) :
    ∃ chosen : ActOut → LDF F ADom.dim ADom.upperDeg,
      ∀ (G : ActOut) (g : LDF F ADom.dim ADom.upperDeg),
        g ∈ targets G →
          Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveOuterTargetAssignmentForAct R G A g)) ≤
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveOuterTargetAssignmentForAct R G A (chosen G))) := by
  classical
  have hperG :
      ∀ G : ActOut,
        ∃ chosen : LDF F ADom.dim ADom.upperDeg,
          ∀ g : LDF F ADom.dim ADom.upperDeg,
            g ∈ targets G →
              Probability.eventProb
                  (fun ω =>
                    outerAct ω = G ∧
                      R.toActiveReader.isErroneous ω ρ
                        (composeActiveOuterTargetAssignmentForAct R G A g)) ≤
                Probability.eventProb
                  (fun ω =>
                    outerAct ω = G ∧
                      R.toActiveReader.isErroneous ω ρ
                        (composeActiveOuterTargetAssignmentForAct R G A chosen)) := by
    intro G
    by_cases hne : (targets G).Nonempty
    · rcases Finset.exists_max_image (targets G)
          (fun g : LDF F ADom.dim ADom.upperDeg =>
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveOuterTargetAssignmentForAct R G A g))) hne with
        ⟨chosen, _hchosen_mem, hmax⟩
      exact ⟨chosen, fun g hg => hmax g hg⟩
    · exact ⟨LDF.zero ADom.dim ADom.upperDeg,
        fun g hg => False.elim (hne ⟨g, hg⟩)⟩
  choose chosen hchosen using hperG
  exact ⟨chosen, hchosen⟩

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadIn]
  [DecidableEq AuxIn] in
/-- The finite α(G,g)-to-α(G) sum inequality. Once `chosen G` maximizes the
erroneous mass over the target list for `G`, the sigma sum over `(G,g)` is at
most `|targets G|` times the chosen mass, summed over `G`. -/
theorem composeActive_sigma_target_sum_le_chosen_card_sum
    [Fintype RandOut] [Fintype ActOut]
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ : ℝ}
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (targets : ActOut → Finset (LDF F ADom.dim ADom.upperDeg))
    (chosen : ActOut → LDF F ADom.dim ADom.upperDeg)
    (hchosen :
      ∀ (G : ActOut) (g : LDF F ADom.dim ADom.upperDeg),
        g ∈ targets G →
          Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveOuterTargetAssignmentForAct R G A g)) ≤
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveOuterTargetAssignmentForAct R G A (chosen G)))) :
    (∑ item : Σ G : ActOut, {g : LDF F ADom.dim ADom.upperDeg // g ∈ targets G},
        Probability.eventProb
          (fun ω =>
            outerAct ω = item.1 ∧
              R.toActiveReader.isErroneous ω ρ
                (composeActiveOuterTargetAssignmentForAct R item.1 A item.2.1))) ≤
      ∑ G : ActOut,
        ((targets G).card : ℝ) *
          Probability.eventProb
            (fun ω =>
              outerAct ω = G ∧
                R.toActiveReader.isErroneous ω ρ
                  (composeActiveOuterTargetAssignmentForAct R G A (chosen G))) := by
  classical
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum ?_
  intro G _hG
  calc
    (∑ g : {g : LDF F ADom.dim ADom.upperDeg // g ∈ targets G},
        Probability.eventProb
          (fun ω =>
            outerAct ω = G ∧
              R.toActiveReader.isErroneous ω ρ
                (composeActiveOuterTargetAssignmentForAct R G A g.1)))
        ≤ ∑ _g : {g : LDF F ADom.dim ADom.upperDeg // g ∈ targets G},
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveOuterTargetAssignmentForAct R G A (chosen G))) := by
          exact Finset.sum_le_sum (fun g _hg => hchosen G g.1 g.2)
    _ = ((targets G).card : ℝ) *
          Probability.eventProb
            (fun ω =>
              outerAct ω = G ∧
                R.toActiveReader.isErroneous ω ρ
                  (composeActiveOuterTargetAssignmentForAct R G A (chosen G))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard :
              Fintype.card {g : LDF F ADom.dim ADom.upperDeg // g ∈ targets G} =
                (targets G).card := by
            simp
          rw [hcard]

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadIn]
  [DecidableEq AuxIn] in
/-- Core bound after taking the paper's finite α(G) maximizers. This combines
the `(G,g)` union decomposition with the finite maximizer inequality, giving
the card-weighted α(G) sum, which `composeActive_chosen_fiber_eventProb_sum_eq` and
`composeActive_chosen_eventProb_le_activeSound` then bound by one restricted-soundness event. -/
theorem exists_composeActive_core_eventProb_le_chosen_card_sum
    [Fintype RandOut] [Fintype ActOut]
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ : ℝ}
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (targets : ActOut → Finset (LDF F ADom.dim ADom.upperDeg))
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g, g ∈ targets (outerAct ω) ∧
        R.toActiveReader.isErroneous ω ρ
          (composeActiveOuterTargetAssignmentForAct R (outerAct ω) A g)) :
    ∃ chosen : ActOut → LDF F ADom.dim ADom.upperDeg,
      Probability.eventProb Core ≤
        ∑ G : ActOut,
          ((targets G).card : ℝ) *
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveOuterTargetAssignmentForAct R G A (chosen G))) := by
  classical
  rcases exists_composeActive_target_event_maximizers R outerAct A targets with
    ⟨chosen, hchosen⟩
  refine ⟨chosen, ?_⟩
  exact
    (composeActive_core_eventProb_le_sigma_target_sum R outerAct A targets Core
      hCore).trans
      (composeActive_sigma_target_sum_le_chosen_card_sum R outerAct A targets
        chosen hchosen)

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadIn]
  [DecidableEq AuxIn] in
/-- The chosen α(G) fiber sum is a single event evaluated at the active domain
of the sampled outer local reader. This is the finite disjointness step before
identifying that event with one global active-feasible assignment. -/
theorem composeActive_chosen_fiber_eventProb_sum_eq
    [Fintype RandOut] [Fintype ActOut]
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ : ℝ}
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (chosen : ActOut → LDF F ADom.dim ADom.upperDeg) :
    (∑ G : ActOut,
      Probability.eventProb
        (fun ω =>
          outerAct ω = G ∧
            R.toActiveReader.isErroneous ω ρ
              (composeActiveOuterTargetAssignmentForAct R G A (chosen G)))) =
      Probability.eventProb
        (fun ω =>
          R.toActiveReader.isErroneous ω ρ
            (composeActiveOuterTargetAssignmentForAct R (outerAct ω) A
              (chosen (outerAct ω)))) := by
  exact DHK.eventProb_fiber_sum_eq outerAct
    (fun G ω =>
      R.toActiveReader.isErroneous ω ρ
        (composeActiveOuterTargetAssignmentForAct R G A (chosen G)))

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadIn]
  [DecidableEq AuxIn] in
/-- Core bound after the paper's α(G) maximizers and a uniform permissible-list
size estimate.  In the intended Lemma 4.21 use, `B = 2 / ρ'` comes from
Claim 4.14. -/
theorem exists_composeActive_core_eventProb_le_cardBound_mul_chosen_event
    [Fintype RandOut] [Fintype ActOut]
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ : ℝ}
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (targets : ActOut → Finset (LDF F ADom.dim ADom.upperDeg))
    (B : ℝ)
    (hcard : ∀ G : ActOut, ((targets G).card : ℝ) ≤ B)
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g, g ∈ targets (outerAct ω) ∧
        R.toActiveReader.isErroneous ω ρ
          (composeActiveOuterTargetAssignmentForAct R (outerAct ω) A g)) :
    ∃ chosen : ActOut → LDF F ADom.dim ADom.upperDeg,
      Probability.eventProb Core ≤
        B *
          Probability.eventProb
            (fun ω =>
              R.toActiveReader.isErroneous ω ρ
                (composeActiveOuterTargetAssignmentForAct R (outerAct ω) A
                  (chosen (outerAct ω)))) := by
  classical
  rcases exists_composeActive_core_eventProb_le_chosen_card_sum R outerAct A
      targets Core hCore with
    ⟨chosen, hcore⟩
  refine ⟨chosen, ?_⟩
  have hweighted :
      (∑ G : ActOut,
          ((targets G).card : ℝ) *
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveOuterTargetAssignmentForAct R G A (chosen G)))) ≤
        ∑ G : ActOut,
          B *
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveOuterTargetAssignmentForAct R G A (chosen G))) := by
    refine Finset.sum_le_sum ?_
    intro G _hG
    exact mul_le_mul_of_nonneg_right (hcard G) (Probability.eventProb_nonneg _)
  calc
    Probability.eventProb Core
        ≤ ∑ G : ActOut,
          ((targets G).card : ℝ) *
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveOuterTargetAssignmentForAct R G A (chosen G))) := hcore
    _ ≤ ∑ G : ActOut,
          B *
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveOuterTargetAssignmentForAct R G A (chosen G))) := hweighted
    _ = B *
          ∑ G : ActOut,
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveOuterTargetAssignmentForAct R G A (chosen G))) := by
          rw [Finset.mul_sum]
    _ = B *
          Probability.eventProb
            (fun ω =>
              R.toActiveReader.isErroneous ω ρ
                (composeActiveOuterTargetAssignmentForAct R (outerAct ω) A
                  (chosen (outerAct ω)))) := by
          rw [composeActive_chosen_fiber_eventProb_sum_eq R outerAct A chosen]

omit [DecidableEq RandOut] [DecidableEq ReadIn] [DecidableEq AuxIn] in
/-- All-active-domain core bound after Claim 4.14. For each old active domain
`G`, use the canonical list of `ρ'`-permissible LDFs for the assignment
`aOf G`; the square-gap estimate bounds every list by `2/ρ'`. The result is
the paper's core estimate just before replacing the chosen fiber event by one
global active-feasible assignment and applying `R.ActiveSound`. -/
theorem exists_composeActive_core_eventProb_le_two_div_mul_chosen_event
    [Fintype RandOut] [Fintype ActOut]
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ ρ₀ : ℝ}
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (aOf : ActOut → ADom.Assignment)
    (hparam : ADom.param = Finset.univ)
    (hρ₀_pos : 0 < ρ₀)
    (hsquare : 4 * ((ADom.upperDeg : ℝ) / (Fintype.card F : ℝ)) ≤ ρ₀ ^ 2)
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g : LDF F ADom.dim ADom.upperDeg,
        ADom.IsPermissible ρ₀ (aOf (outerAct ω)) g ∧
          R.toActiveReader.isErroneous ω ρ
            (composeActiveOuterTargetAssignmentForAct R (outerAct ω) A g)) :
    ∃ chosen : ActOut → LDF F ADom.dim ADom.upperDeg,
      Probability.eventProb Core ≤
        (2 / ρ₀) *
          Probability.eventProb
            (fun ω =>
              R.toActiveReader.isErroneous ω ρ
                (composeActiveOuterTargetAssignmentForAct R (outerAct ω) A
                  (chosen (outerAct ω)))) := by
  classical
  let targets : ActOut → Finset (LDF F ADom.dim ADom.upperDeg) :=
    fun G => domainPermissibleLDFs ADom (aOf G) ρ₀
  have hcard : ∀ G : ActOut, ((targets G).card : ℝ) ≤ 2 / ρ₀ := by
    intro G
    exact domainPermissibleLDFs_card_le_two_div_of_square_gap_of_param_eq_univ
      ADom hparam (aOf G) hρ₀_pos hsquare
  have hCore_targets :
      ∀ ω, Core ω →
        ∃ g, g ∈ targets (outerAct ω) ∧
          R.toActiveReader.isErroneous ω ρ
            (composeActiveOuterTargetAssignmentForAct R (outerAct ω) A g) := by
    intro ω hω
    rcases hCore ω hω with ⟨g, hgperm, herr⟩
    exact ⟨g, (mem_domainPermissibleLDFs_iff ADom (aOf (outerAct ω)) ρ₀ g).mpr
      hgperm, herr⟩
  exact exists_composeActive_core_eventProb_le_cardBound_mul_chosen_event
    R outerAct A targets (2 / ρ₀) hcard Core hCore_targets

omit [Fintype F] [DecidableEq RandOut] [DecidableEq ReadIn]
  [DecidableEq AuxIn] in
/-- The chosen α(G)-fiber event is bounded by the original reader's restricted
soundness. The single assignment is the global maximizer assignment that
installs the chosen LDF on every active domain at once. -/
theorem composeActive_chosen_eventProb_le_activeSound
    [Fintype RandOut]
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    {ρ ε : ℝ} (hsound : R.ActiveSound ρ ε)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (chosen : ActOut → LDF F ADom.dim ADom.upperDeg) :
    Probability.eventProb
        (fun ω =>
          R.toActiveReader.isErroneous ω ρ
            (composeActiveOuterTargetAssignmentForAct R (outerAct ω) A
              (chosen (outerAct ω)))) ≤
      ε := by
  exact
    (Probability.eventProb_mono (fun ω hω =>
      composeActive_outer_chosen_isErroneous_of_target_isErroneous
        R outerAct hreadAct A chosen hω)).trans
      (hsound (composeActiveOuterChosenAssignment R A chosen)
        (composeActiveOuterChosenAssignment_activeAssignment R A chosen))

omit [DecidableEq RandOut] [DecidableEq ReadIn] [DecidableEq AuxIn] in
/-- All-active-domain core estimate in the paper's Lemma 4.21 shape. This is
the α(G)-maximizer/counting argument completed by one invocation of restricted
soundness for the global chosen assignment. -/
theorem composeActive_core_eventProb_le_two_div_mul_activeSound
    [Fintype RandOut] [Fintype ActOut]
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    {ρ ρ₀ ε : ℝ} (hsound : R.ActiveSound ρ ε)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (aOf : ActOut → ADom.Assignment)
    (hparam : ADom.param = Finset.univ)
    (hρ₀_pos : 0 < ρ₀)
    (hsquare : 4 * ((ADom.upperDeg : ℝ) / (Fintype.card F : ℝ)) ≤ ρ₀ ^ 2)
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g : LDF F ADom.dim ADom.upperDeg,
        ADom.IsPermissible ρ₀ (aOf (outerAct ω)) g ∧
          R.toActiveReader.isErroneous ω ρ
            (composeActiveOuterTargetAssignmentForAct R (outerAct ω) A g)) :
    Probability.eventProb Core ≤ (2 / ρ₀) * ε := by
  classical
  rcases exists_composeActive_core_eventProb_le_two_div_mul_chosen_event
      R outerAct A aOf hparam hρ₀_pos hsquare Core hCore with
    ⟨chosen, hcore⟩
  have hchosen :
      Probability.eventProb
          (fun ω =>
            R.toActiveReader.isErroneous ω ρ
              (composeActiveOuterTargetAssignmentForAct R (outerAct ω) A
                (chosen (outerAct ω)))) ≤
        ε :=
    composeActive_chosen_eventProb_le_activeSound R outerAct hreadAct
      hsound A chosen
  calc
    Probability.eventProb Core
        ≤ (2 / ρ₀) *
          Probability.eventProb
            (fun ω =>
              R.toActiveReader.isErroneous ω ρ
                (composeActiveOuterTargetAssignmentForAct R (outerAct ω) A
                  (chosen (outerAct ω)))) := hcore
    _ ≤ (2 / ρ₀) * ε := by
          exact mul_le_mul_of_nonneg_left hchosen
            (div_nonneg (by norm_num) hρ₀_pos.le)

omit [DecidableEq RandOut] [DecidableEq ReadIn] [DecidableEq AuxIn] in
/-- Fixed-active-domain core bound after applying the paper's Claim 4.14
square-gap permissible-list estimate: the step `γ(G) ≤ (2/ρ')·ε` of Lemma 4.21 for one active
domain `G`.

The hypothesis `ADom.param = univ` is needed because Claim 4.14 counts
agreement-heavy LDFs on the whole cube, while `Domain.IsPermissible` is
defined over an arbitrary finite parameter subset. -/
theorem composeActiveOuterTargetForAct_eventProb_core_le_two_div_mul
    [Fintype RandOut]
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    {ρ ρ₀ ε : ℝ} (hsound : R.ActiveSound ρ ε) (hε_nonneg : 0 ≤ ε)
    (G : ActOut)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (a : ADom.Assignment)
    (hparam : ADom.param = Finset.univ)
    (hρ₀_pos : 0 < ρ₀)
    (hsquare : 4 * ((ADom.upperDeg : ℝ) / (Fintype.card F : ℝ)) ≤ ρ₀ ^ 2)
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g : LDF F ADom.dim ADom.upperDeg,
        ADom.IsPermissible ρ₀ a g ∧
          R.toActiveReader.isErroneous ω ρ
            (composeActiveOuterTargetAssignmentForAct R G A g)) :
    Probability.eventProb Core ≤ (2 / ρ₀) * ε := by
  classical
  let targets := domainPermissibleLDFs ADom a ρ₀
  have hCore_targets :
      ∀ ω, Core ω →
        ∃ g, g ∈ targets ∧
          R.toActiveReader.isErroneous ω ρ
            (composeActiveOuterTargetAssignmentForAct R G A g) := by
    intro ω hω
    rcases hCore ω hω with ⟨g, hgperm, herr⟩
    exact ⟨g, (mem_domainPermissibleLDFs_iff ADom a ρ₀ g).mpr hgperm, herr⟩
  have hcore :
      Probability.eventProb Core ≤ (targets.card : ℝ) * ε :=
    composeActiveOuterTargetForAct_eventProb_core_le_card_mul R hsound
      G A targets Core hCore_targets
  have hcard : (targets.card : ℝ) ≤ 2 / ρ₀ := by
    exact domainPermissibleLDFs_card_le_two_div_of_square_gap_of_param_eq_univ
      ADom hparam a hρ₀_pos hsquare
  exact hcore.trans (mul_le_mul_of_nonneg_right hcard hε_nonneg)

/-- Lemma 4.21 for a fixed assignment. Let the outer reader be `(ρ, ε)`-sound and every inner
reader `(ρ₀, εp)`-sound, with `ADom.param = univ` and `4 · ADom.upperDeg/|F| ≤ ρ₀²`. Let `A` be an
active-feasible assignment of the composed reader such that, for every outer sample `ω`, the
base-domain assignment seen by the inner reader `I ω` is `aOf (outerAct ω)`, an assignment
depending only on the active domain of `ω` (hypothesis `hdomain`). Then the composed reader is
`ρ`-erroneous on at most an `εp + (2/ρ₀) ε` fraction of samples.

`composeActive` does not identify the inner domain variables of samples with the same active
domain, so `hdomain` is a hypothesis; each construction proves it for its own variable
embedding. -/
theorem composeActive_eventProb_isErroneous_le_peripheral_add_core
    [Fintype RandOut] [Fintype RandIn] [Fintype ActOut]
    [Nonempty RandOut] [Nonempty RandIn]
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    {ρ ρ₀ ε εp : ℝ}
    (houterSound : R.ActiveSound ρ ε)
    (hinnerSound : ∀ ω : RandOut, (I ω).ActiveSound ρ₀ εp)
    (A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F)
    (hA : (composeActive R I outerAct readIndex hreadAct hreadPoint).ActiveAssignment A)
    (aOf : ActOut → ADom.Assignment)
    (hdomain : ∀ ω : RandOut,
      ConcreteTupleReader.domainAssignment ((I ω).toActiveReader)
          (composeActiveInnerAssignment (AuxOut := AuxOut) ω A) =
        aOf (outerAct ω))
    (hparam : ADom.param = Finset.univ)
    (hρ₀_pos : 0 < ρ₀)
    (hsquare : 4 * ((ADom.upperDeg : ℝ) / (Fintype.card F : ℝ)) ≤ ρ₀ ^ 2) :
    Probability.eventProb
        (fun sample : RandOut × RandIn =>
          ConcreteTupleReader.isErroneous
            ((composeActive R I outerAct readIndex hreadAct hreadPoint).toActiveReader)
            sample ρ A) ≤
      εp + (2 / ρ₀) * ε := by
  classical
  let T := (composeActive R I outerAct readIndex hreadAct hreadPoint).toActiveReader
  let Peripheral : RandOut × RandIn → Prop :=
    fun sample =>
      ((I sample.1).toActiveReader).isErroneous sample.2 ρ₀
        (composeActiveInnerAssignment (AuxOut := AuxOut) sample.1 A)
  let CoreL : RandOut → Prop :=
    fun ω => ∃ η : RandIn, T.isErroneous (ω, η) ρ A ∧ ¬ Peripheral (ω, η)
  have hdecomp :
      ∀ sample : RandOut × RandIn,
        T.isErroneous sample ρ A → Peripheral sample ∨ CoreL sample.1 := by
    intro sample herr
    by_cases hper : Peripheral sample
    · exact Or.inl hper
    · exact Or.inr ⟨sample.2, herr, hper⟩
  have hperipheral :
      Probability.eventProb Peripheral ≤ εp := by
    exact composeActive_peripheral_eventProb_le_of_innerActiveSound
      R I outerAct readIndex hreadAct hreadPoint hinnerSound hA
  have hCoreWitness :
      ∀ ω, CoreL ω →
        ∃ g : LDF F ADom.dim ADom.upperDeg,
          ADom.IsPermissible ρ₀ (aOf (outerAct ω)) g ∧
            R.toActiveReader.isErroneous ω ρ
              (composeActiveOuterTargetAssignmentForAct R (outerAct ω) A g) := by
    intro ω hω
    rcases hω with ⟨η, herr, hnotPer⟩
    rcases composeActive_isErroneous_imp_peripheral_or_outer_target
        R I outerAct readIndex hreadAct hreadPoint herr with
      hper | hcore
    · exact False.elim (hnotPer hper)
    · rcases hcore with ⟨g, hgperm, herrOuter⟩
      refine ⟨g, ?_, ?_⟩
      · rwa [← hdomain ω]
      · simpa [composeActiveOuterTargetAssignment] using herrOuter
  have hcore :
      Probability.eventProb CoreL ≤ (2 / ρ₀) * ε :=
    composeActive_core_eventProb_le_two_div_mul_activeSound
      R outerAct hreadAct houterSound A aOf hparam hρ₀_pos hsquare CoreL
      hCoreWitness
  calc
    Probability.eventProb (fun sample : RandOut × RandIn => T.isErroneous sample ρ A)
        ≤ Probability.eventProb (fun sample : RandOut × RandIn =>
          Peripheral sample ∨ CoreL sample.1) :=
          Probability.eventProb_mono hdecomp
    _ ≤ Probability.eventProb Peripheral +
          Probability.eventProb (fun sample : RandOut × RandIn => CoreL sample.1) :=
          DHK.eventProb_or_le Peripheral (fun sample : RandOut × RandIn => CoreL sample.1)
    _ = Probability.eventProb Peripheral + Probability.eventProb CoreL := by
          rw [DHK.eventProb_fst (β := RandIn) CoreL]
    _ ≤ εp + (2 / ρ₀) * ε := by
          exact add_le_add hperipheral hcore

/-- **DFKRS Lemma 4.21**, restricted-soundness form of the §4.5 composition theorem: under the
hypotheses of `composeActive_eventProb_isErroneous_le_peripheral_add_core`, the composed reader
is `(ρ, εp + (2/ρ₀) ε)`-sound. The hypothesis `hdomainStable` requires that every active-feasible
assignment of the composed reader induce, on each inner reader `I ω`, an assignment depending
only on the old active domain `outerAct ω`. -/
theorem composeActive_activeSound_of_innerActiveSound_and_domainAssignments
    [Fintype RandOut] [Fintype RandIn] [Fintype ActOut]
    [Nonempty RandOut] [Nonempty RandIn]
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    {ρ ρ₀ ε εp : ℝ}
    (houterSound : R.ActiveSound ρ ε)
    (hinnerSound : ∀ ω : RandOut, (I ω).ActiveSound ρ₀ εp)
    (hdomainStable :
      ∀ A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F,
        (composeActive R I outerAct readIndex hreadAct hreadPoint).ActiveAssignment A →
          ∃ aOf : ActOut → ADom.Assignment,
            ∀ ω : RandOut,
              ConcreteTupleReader.domainAssignment ((I ω).toActiveReader)
                  (composeActiveInnerAssignment (AuxOut := AuxOut) ω A) =
                aOf (outerAct ω))
    (hparam : ADom.param = Finset.univ)
    (hρ₀_pos : 0 < ρ₀)
    (hsquare : 4 * ((ADom.upperDeg : ℝ) / (Fintype.card F : ℝ)) ≤ ρ₀ ^ 2) :
    (composeActive R I outerAct readIndex hreadAct hreadPoint).ActiveSound ρ
      (εp + (2 / ρ₀) * ε) := by
  intro A hA
  rcases hdomainStable A hA with ⟨aOf, hdomain⟩
  exact composeActive_eventProb_isErroneous_le_peripheral_add_core
    R I outerAct readIndex hreadAct hreadPoint houterSound hinnerSound A hA
    aOf hdomain hparam hρ₀_pos hsquare

end CompositionCoreCounting

omit [Fintype F] in
/-- Replace the active domain by a paper extension.  The local tests,
evaluators, target tuple, and auxiliary variables are unchanged; active read
points are renamed by the extension gluing. -/
def extendActive
    (E : Domain.PaperExtension F)
    (R : ActiveReadTupleData D E.dom_in Rand k Act Read Aux) :
    ActiveReadTupleData D E.dom_out Rand k Act Read Aux where
  xs := R.xs
  readAct := R.readAct
  readPoint := fun r => E.gluing (R.readPoint r)
  readPoint_mem := by
    intro r
    exact E.gluing_mem (R.readPoint_mem r)
  domainVarAux := R.domainVarAux
  localTests := R.localTests
  evaluators := R.evaluators
  activeEncoding := fun f a => E.encodeGood (R.activeEncoding f a)
  auxEncoding := R.auxEncoding
  encoding_domain := by
    intro f x
    exact R.encoding_domain f x
  encoding_accepts := by
    intro f ω L hL
    have hassign :
        activeReadEncoding R.readAct (fun r => E.gluing (R.readPoint r))
            (fun a => E.encodeGood (R.activeEncoding f a)) (R.auxEncoding f) =
          activeReadEncoding R.readAct R.readPoint (R.activeEncoding f) (R.auxEncoding f) := by
      funext v
      cases v with
      | inl r =>
          exact E.encodeGood_spec (R.activeEncoding f (R.readAct r)) (R.readPoint_mem r)
      | inr v =>
          rfl
    rw [hassign]
    exact R.encoding_accepts f ω L hL
  encoding_evaluator := by
    intro f ω i
    have hassign :
        activeReadEncoding R.readAct (fun r => E.gluing (R.readPoint r))
            (fun a => E.encodeGood (R.activeEncoding f a)) (R.auxEncoding f) =
          activeReadEncoding R.readAct R.readPoint (R.activeEncoding f) (R.auxEncoding f) := by
      funext v
      cases v with
      | inl r =>
          exact E.encodeGood_spec (R.activeEncoding f (R.readAct r)) (R.readPoint_mem r)
      | inr v =>
          rfl
    rw [hassign]
    exact R.encoding_evaluator f ω i

omit [Fintype F] [DecidableEq Read] [DecidableEq Act] [DecidableEq Aux] in
@[simp] theorem extendActive_readAct
    (E : Domain.PaperExtension F)
    (R : ActiveReadTupleData D E.dom_in Rand k Act Read Aux)
    (read : Read) :
    (extendActive E R).readAct read = R.readAct read := rfl

omit [Fintype F] [DecidableEq Read] [DecidableEq Act] [DecidableEq Aux] in
/-- Applying a paper extension changes only active read points, not which read
variables a sampled local reader uses. -/
@[simp] theorem extendActive_outerReadUsed
    (E : Domain.PaperExtension F)
    (R : ActiveReadTupleData D E.dom_in Rand k Act Read Aux)
    (ω : Rand) (read : Read) :
    (extendActive E R).outerReadUsed ω read ↔ R.outerReadUsed ω read := by
  simp [outerReadUsed, extendActive]

omit [Fintype F] [DecidableEq Read] [DecidableEq Act] [DecidableEq Aux] in
/-- Active-feasible assignments for the extended reader restrict to
active-feasible assignments for the original reader.  This is the restriction
property of Definition 4.17, pointwise over active domains. -/
theorem activeAssignment_of_extendActive
    (E : Domain.PaperExtension F)
    (R : ActiveReadTupleData D E.dom_in Rand k Act Read Aux)
    {A : LinearActiveReadVar Read Aux → F} :
    (extendActive E R).ActiveAssignment A → R.ActiveAssignment A := by
  intro hA
  obtain ⟨activeOut, aux, hval⟩ := hA
  refine ⟨fun a => E.restrictFeasible (activeOut a), aux, ?_⟩
  intro v
  cases v with
  | inl r =>
      calc
        A (Sum.inl r) =
            (activeOut (R.readAct r)).eval (E.gluing (R.readPoint r)) := by
          exact hval (Sum.inl r)
        _ = (E.restrictFeasible (activeOut (R.readAct r))).eval (R.readPoint r) := by
          exact (E.restrictFeasible_spec
            (activeOut (R.readAct r)) (R.readPoint_mem r)).symm
  | inr v =>
      exact hval (Sum.inr v)

omit [Fintype F] [DecidableEq Act] in
/-- Replacing the active domain by an extension does not change the erroneous event of a local
reader under a given assignment; only the active-feasibility predicate changes. -/
theorem extendActive_isErroneous_iff
    (E : Domain.PaperExtension F)
    (R : ActiveReadTupleData D E.dom_in Rand k Act Read Aux)
    (ω : Rand) (ρ : ℝ) (A : LinearActiveReadVar Read Aux → F) :
    (extendActive E R).toActiveReader.isErroneous ω ρ A ↔
      R.toActiveReader.isErroneous ω ρ A := by
  rfl

omit [Fintype F] [DecidableEq Act] in
/-- **DFKRS Proposition 4.18**, restricted-reader form. Applying a
paper extension to the active domains preserves the restricted `(ρ, ε)`
soundness parameters. -/
theorem extendActive_activeSound [Fintype Rand]
    (E : Domain.PaperExtension F)
    (R : ActiveReadTupleData D E.dom_in Rand k Act Read Aux) {ρ ε : ℝ}
    (hsound : R.ActiveSound ρ ε) :
    (extendActive E R).ActiveSound ρ ε := by
  intro A hA
  have hAin : R.ActiveAssignment A := activeAssignment_of_extendActive E R hA
  have h := hsound A hAin
  simpa [extendActive_isErroneous_iff E R] using h

omit [Fintype F] in
/-- When the active domain has been linearized, a restricted active-reader is
the same pre-final many-active-domain reader used by the final coefficient
replacement of §4.6. -/
noncomputable def toMultiLinear
    (R : ActiveReadTupleData D ADom Rand k Act Read Aux)
    (hlower : ADom.lowerDeg = 1) :
    ConcreteTupleReader.MultiLinearActiveReadTupleData
      D Rand k ADom.dim Act Read Aux := by
  exact
    { xs := R.xs
      readAct := R.readAct
      readPoint := R.readPoint
      domainVarAux := R.domainVarAux
      localTests := R.localTests
      evaluators := R.evaluators
      activeEncoding := fun f a => (R.activeEncoding f a).ofLE (by rw [hlower])
      auxEncoding := R.auxEncoding
      encoding_domain := R.encoding_domain
      encoding_accepts := by
        intro f ω L hL
        change
          L.eval (activeReadEncoding R.readAct R.readPoint
            (R.activeEncoding f) (R.auxEncoding f)) = 0
        exact R.encoding_accepts f ω L hL
      encoding_evaluator := by
        intro f ω i
        change
          (R.evaluators ω i).eval (activeReadEncoding R.readAct R.readPoint
            (R.activeEncoding f) (R.auxEncoding f)) = f.eval (R.xs i)
        exact R.encoding_evaluator f ω i }

omit [Fintype F] [DecidableEq Act] in
/-- The conversion to `MultiLinearActiveReadTupleData` preserves the erroneous event; it changes
only the degree cast in the encoding, which `isErroneous` does not inspect. -/
theorem toMultiLinear_isErroneous_iff
    (R : ActiveReadTupleData D ADom Rand k Act Read Aux)
    (hlower : ADom.lowerDeg = 1)
    (ω : Rand) (ρ : ℝ) (A : LinearActiveReadVar Read Aux → F) :
    (R.toMultiLinear hlower).toActiveReader.isErroneous ω ρ A ↔
      R.toActiveReader.isErroneous ω ρ A := by
  rfl

omit [Fintype F] [DecidableEq Act] in
/-- The linearized-domain conversion preserves restricted active soundness. -/
theorem toMultiLinear_activeSound [Fintype Rand]
    (R : ActiveReadTupleData D ADom Rand k Act Read Aux)
    (hlower : ADom.lowerDeg = 1) (hupper : ADom.upperDeg = 1)
    {ρ ε : ℝ} (hsound : R.ActiveSound ρ ε) :
    (R.toMultiLinear hlower).ActiveSound ρ ε := by
  intro A hA
  have hA' : R.ActiveAssignment A := by
    rcases hA with ⟨active, aux, hval⟩
    refine ⟨fun a => (active a).ofLE (by rw [hupper]), aux, ?_⟩
    intro v
    change A v = activeReadEncoding R.readAct R.readPoint active aux v
    exact hval v
  simpa [toMultiLinear_isErroneous_iff R hlower] using hsound A hA'

end ActiveReadTupleData

/-- A family, indexed by equations `Eq`, of restricted active readers sharing the active domain,
the auxiliary variables, the encodings and the base-domain table variables. The fields are those
of `ActiveReadTupleData`, with the target tuple, read charts, local tests and evaluators depending
on the equation. The CR constructor works with such families before the final Section 4.6
coefficient replacement. -/
structure SharedActiveReadTupleFamily (D ADom : Domain F) (Eq Local : Type)
    (k : ℕ) (Act Read Aux : Type) where
  xs : Eq → Fin k → (Fin D.dim → F)
  readAct : Eq → Read → Act
  readPoint : Eq → Read → Fin ADom.dim → F
  readPoint_mem : ∀ e r, readPoint e r ∈ ADom.param
  domainVarAux : (Fin D.dim → F) → Aux
  localTests : Eq → Local → List (LinearForm F (LinearActiveReadVar Read Aux))
  evaluators : Eq → Local → Fin k → LinearForm F (LinearActiveReadVar Read Aux)
  activeEncoding : LDF F D.dim D.lowerDeg → Act → LDF F ADom.dim ADom.lowerDeg
  auxEncoding : LDF F D.dim D.lowerDeg → Aux → F
  encoding_domain :
    ∀ (f : LDF F D.dim D.lowerDeg) (x : Fin D.dim → F),
      auxEncoding f (domainVarAux x) = f.eval x
  encoding_accepts :
    ∀ (f : LDF F D.dim D.lowerDeg) (e : Eq) (ω : Local),
      ∀ L ∈ localTests e ω,
        L.eval
          (activeReadEncoding (readAct e) (readPoint e)
            (activeEncoding f) (auxEncoding f)) = 0
  encoding_evaluator :
    ∀ (f : LDF F D.dim D.lowerDeg) (e : Eq) (ω : Local) (i : Fin k),
      (evaluators e ω i).eval
          (activeReadEncoding (readAct e) (readPoint e)
            (activeEncoding f) (auxEncoding f)) =
        f.eval (xs e i)

namespace SharedActiveReadTupleFamily

variable {Eq Local : Type} {Act Read Aux : Type}
variable [DecidableEq Read] [DecidableEq Act] [DecidableEq Aux]

omit [Fintype F] in
/-- Extract the fixed-tuple restricted active-reader for one equation. -/
def toData
    (R : SharedActiveReadTupleFamily D ADom Eq Local k Act Read Aux)
    (e : Eq) : ActiveReadTupleData D ADom Local k Act Read Aux where
  xs := R.xs e
  readAct := R.readAct e
  readPoint := R.readPoint e
  readPoint_mem := R.readPoint_mem e
  domainVarAux := R.domainVarAux
  localTests := R.localTests e
  evaluators := R.evaluators e
  activeEncoding := R.activeEncoding
  auxEncoding := R.auxEncoding
  encoding_domain := R.encoding_domain
  encoding_accepts := by
    intro f ω L hL
    exact R.encoding_accepts f e ω L hL
  encoding_evaluator := by
    intro f ω i
    exact R.encoding_evaluator f e ω i

omit [Fintype F] in
/-- Shared-family version of `ActiveReadTupleData.fullReadIndex`: pad each
sampled local reader by the whole finite shared read alphabet. -/
noncomputable def fullReadIndex [Fintype Read]
    (R : SharedActiveReadTupleFamily D ADom Eq Local k Act Read Aux)
    (e : Eq) (ω : Local) :
    {read : Read // (R.toData e).outerReadUsed ω read} →
      Fin (Fintype.card Read) :=
  (R.toData e).fullReadIndex ω

omit [Fintype F] in
/-- Shared-family version of the padded read-point tuple. -/
noncomputable def fullReadXs [Fintype Read]
    (R : SharedActiveReadTupleFamily D ADom Eq Local k Act Read Aux)
    (e : Eq) :
    Fin (Fintype.card Read) → Fin ADom.dim → F :=
  (R.toData e).fullReadXs

omit [Fintype F] [DecidableEq Read] [DecidableEq Act] [DecidableEq Aux] in
/-- The shared padded read tuple reads back every active read used by a sampled
local reader. -/
theorem fullReadXs_fullReadIndex [Fintype Read]
    (R : SharedActiveReadTupleFamily D ADom Eq Local k Act Read Aux)
    (e : Eq) (ω : Local) (read : Read)
    (hused : (R.toData e).outerReadUsed ω read) :
    R.fullReadXs e (R.fullReadIndex e ω ⟨read, hused⟩) =
      R.readPoint e read := by
  exact (R.toData e).fullReadXs_fullReadIndex ω read hused

omit [Fintype F] in
/-- Shared-family bounded touched-read index for one sampled outer local
reader.  The bound is local to `(e, ω)`, unlike `fullReadIndex`, which uses the
entire shared read alphabet. -/
noncomputable def boundedReadIndex
    (R : SharedActiveReadTupleFamily D ADom Eq Local k Act Read Aux)
    (e : Eq) (ω : Local)
    {B : ℕ} (hB : ((R.toData e).outerReadSupport ω).card ≤ B) :
    {read : Read // (R.toData e).outerReadUsed ω read} → Fin (max 1 B) :=
  (R.toData e).boundedReadIndex ω hB

omit [Fintype F] in
/-- Shared-family bounded tuple of active-domain read points touched by a
single sampled outer local reader. -/
noncomputable def boundedReadXs
    (R : SharedActiveReadTupleFamily D ADom Eq Local k Act Read Aux)
    (e : Eq) (ω : Local)
    {B : ℕ} (hB : ((R.toData e).outerReadSupport ω).card ≤ B) :
    Fin (max 1 B) → Fin ADom.dim → F :=
  (R.toData e).boundedReadXs ω hB

omit [Fintype F] [DecidableEq Act] in
/-- The shared bounded touched-read tuple reads back every active read used by
the sampled local reader. -/
theorem boundedReadXs_boundedReadIndex
    (R : SharedActiveReadTupleFamily D ADom Eq Local k Act Read Aux)
    (e : Eq) (ω : Local)
    {B : ℕ} (hB : ((R.toData e).outerReadSupport ω).card ≤ B)
    (read : Read) (hused : (R.toData e).outerReadUsed ω read) :
    R.boundedReadXs e ω hB (R.boundedReadIndex e ω hB ⟨read, hused⟩) =
      R.readPoint e read := by
  exact (R.toData e).boundedReadXs_boundedReadIndex ω hB read hused

omit [Fintype F] in
/-- Apply a paper extension to the shared active domain. -/
def extendActive
    (E : Domain.PaperExtension F)
    (R : SharedActiveReadTupleFamily D E.dom_in Eq Local k Act Read Aux) :
    SharedActiveReadTupleFamily D E.dom_out Eq Local k Act Read Aux where
  xs := R.xs
  readAct := R.readAct
  readPoint := fun e r => E.gluing (R.readPoint e r)
  readPoint_mem := by
    intro e r
    exact E.gluing_mem (R.readPoint_mem e r)
  domainVarAux := R.domainVarAux
  localTests := R.localTests
  evaluators := R.evaluators
  activeEncoding := fun f a => E.encodeGood (R.activeEncoding f a)
  auxEncoding := R.auxEncoding
  encoding_domain := by
    intro f x
    exact R.encoding_domain f x
  encoding_accepts := by
    intro f e ω L hL
    have hassign :
        activeReadEncoding (R.readAct e) (fun r => E.gluing (R.readPoint e r))
            (fun a => E.encodeGood (R.activeEncoding f a)) (R.auxEncoding f) =
          activeReadEncoding (R.readAct e) (R.readPoint e)
            (R.activeEncoding f) (R.auxEncoding f) := by
      funext v
      cases v with
      | inl r =>
          exact E.encodeGood_spec (R.activeEncoding f (R.readAct e r))
            (R.readPoint_mem e r)
      | inr v =>
          rfl
    rw [hassign]
    exact R.encoding_accepts f e ω L hL
  encoding_evaluator := by
    intro f e ω i
    have hassign :
        activeReadEncoding (R.readAct e) (fun r => E.gluing (R.readPoint e r))
            (fun a => E.encodeGood (R.activeEncoding f a)) (R.auxEncoding f) =
          activeReadEncoding (R.readAct e) (R.readPoint e)
            (R.activeEncoding f) (R.auxEncoding f) := by
      funext v
      cases v with
      | inl r =>
          exact E.encodeGood_spec (R.activeEncoding f (R.readAct e r))
            (R.readPoint_mem e r)
      | inr v =>
          rfl
    rw [hassign]
    exact R.encoding_evaluator f e ω i

omit [Fintype F] [DecidableEq Read] [DecidableEq Act] [DecidableEq Aux] in
/-- Extracting after extension is definitionally the same reader as extending
the extracted fixed-tuple reader. -/
theorem toData_extendActive
    (E : Domain.PaperExtension F)
    (R : SharedActiveReadTupleFamily D E.dom_in Eq Local k Act Read Aux) (e : Eq) :
    (extendActive E R).toData e = ActiveReadTupleData.extendActive E (R.toData e) := rfl

omit [Fintype F] [DecidableEq Read] [DecidableEq Act] [DecidableEq Aux] in
@[simp] theorem extendActive_readAct
    (E : Domain.PaperExtension F)
    (R : SharedActiveReadTupleFamily D E.dom_in Eq Local k Act Read Aux)
    (e : Eq) (read : Read) :
    (extendActive E R).readAct e read = R.readAct e read := rfl

omit [Fintype F] [DecidableEq Read] [DecidableEq Act] [DecidableEq Aux] in
/-- Shared-family version of `ActiveReadTupleData.extendActive_outerReadUsed`. -/
@[simp] theorem extendActive_outerReadUsed
    (E : Domain.PaperExtension F)
    (R : SharedActiveReadTupleFamily D E.dom_in Eq Local k Act Read Aux)
    (e : Eq) (ω : Local) (read : Read) :
    ((extendActive E R).toData e).outerReadUsed ω read ↔
      (R.toData e).outerReadUsed ω read := by
  rw [toData_extendActive]
  exact ActiveReadTupleData.extendActive_outerReadUsed E (R.toData e) ω read

omit [Fintype F] [DecidableEq Read] [DecidableEq Act] [DecidableEq Aux] in
/-- If every read used by the local reader `(e, ω)` lies in the active domain `outerAct e ω`, the
same holds after applying an extension, since the extension does not change which reads are
used. -/
theorem extendActive_readAct_eq_of_outerReadUsed
    (E : Domain.PaperExtension F)
    (R : SharedActiveReadTupleFamily D E.dom_in Eq Local k Act Read Aux)
    (outerAct : Eq → Local → Act)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : Read)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (e : Eq) (ω : Local) (read : Read)
    (hused : ((extendActive E R).toData e).outerReadUsed ω read) :
    (extendActive E R).readAct e read = outerAct e ω := by
  exact hreadAct e ω read ((extendActive_outerReadUsed E R e ω read).mp hused)

omit [Fintype F] [DecidableEq Act] in
/-- Pointwise Proposition 4.18 for a shared family. -/
theorem extendActive_activeSound [Fintype Local]
    (E : Domain.PaperExtension F)
    (R : SharedActiveReadTupleFamily D E.dom_in Eq Local k Act Read Aux) {ρ ε : ℝ}
    (hsound : ∀ e : Eq, (R.toData e).ActiveSound ρ ε) :
    ∀ e : Eq, ((extendActive E R).toData e).ActiveSound ρ ε := by
  intro e
  rw [toData_extendActive E R e]
  exact ActiveReadTupleData.extendActive_activeSound E (R.toData e) (hsound e)

omit [Fintype F] in
/-- Shared-family version of the linearized-domain conversion to the pre-final
many-active-domain reader of §4.6. -/
noncomputable def toSharedMultiLinear
    (R : SharedActiveReadTupleFamily D ADom Eq Local k Act Read Aux)
    (hlower : ADom.lowerDeg = 1) :
    ConcreteTupleReader.SharedMultiLinearActiveReadTupleFamily
      D Eq Local k ADom.dim Act Read Aux := by
  exact
    { xs := R.xs
      readAct := R.readAct
      readPoint := R.readPoint
      domainVarAux := R.domainVarAux
      localTests := R.localTests
      evaluators := R.evaluators
      activeEncoding := fun f a => (R.activeEncoding f a).ofLE (by rw [hlower])
      auxEncoding := R.auxEncoding
      encoding_domain := R.encoding_domain
      encoding_accepts := by
        intro f e ω L hL
        change
          L.eval (activeReadEncoding (R.readAct e) (R.readPoint e)
            (R.activeEncoding f) (R.auxEncoding f)) = 0
        exact R.encoding_accepts f e ω L hL
      encoding_evaluator := by
        intro f e ω i
        change
          (R.evaluators e ω i).eval
              (activeReadEncoding (R.readAct e) (R.readPoint e)
                (R.activeEncoding f) (R.auxEncoding f)) =
            f.eval (R.xs e i)
        exact R.encoding_evaluator f e ω i }

omit [Fintype F] [DecidableEq Read] [DecidableEq Act] [DecidableEq Aux] in
/-- Extracting a fixed equation after the shared-family linearized-domain
conversion agrees with the fixed-reader conversion. -/
theorem toSharedMultiLinear_toData
    (R : SharedActiveReadTupleFamily D ADom Eq Local k Act Read Aux)
    (hlower : ADom.lowerDeg = 1) (e : Eq) :
    (R.toSharedMultiLinear hlower).toData e =
      (R.toData e).toMultiLinear hlower := by
  rfl

omit [Fintype F] [DecidableEq Act] in
/-- Pointwise restricted soundness transfers from a linearized active-reader
family to the pre-final many-active-domain family used by §4.6. -/
theorem toSharedMultiLinear_activeSound [Fintype Local]
    (R : SharedActiveReadTupleFamily D ADom Eq Local k Act Read Aux)
    (hlower : ADom.lowerDeg = 1) (hupper : ADom.upperDeg = 1)
    {ρ ε : ℝ} (hsound : ∀ e : Eq, (R.toData e).ActiveSound ρ ε) :
    ∀ e : Eq, ((R.toSharedMultiLinear hlower).toData e).ActiveSound ρ ε := by
  intro e
  rw [toSharedMultiLinear_toData R hlower e]
  exact ActiveReadTupleData.toMultiLinear_activeSound
    (R.toData e) hlower hupper (hsound e)

end SharedActiveReadTupleFamily

end

end
end PCP.DFKRS
