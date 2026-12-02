import Mathlib.Tactic
import CslibFrontier.Logics.Propositional.CNF.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Parser and source size for exact-three CNF words -/

namespace PCP.HarshaSudan

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierUnaryMaximum_computableInPolyTime :
    ComputableInPolyTime (fun l : List ℕ => l.foldl max 0) (encList encUnary) encUnary := by
  let input := encList encUnary
  let context := encPair input encUnary
  have hstep : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ => max p.1.2 p.2) (encPair context encUnary) encUnary :=
    unary_max.comp (((snd input encUnary).comp (fst context encUnary)).prod (snd context encUnary))
  have hraw : ComputableInPolyTime (fun l : List ℕ => input l) input encBits :=
    (id' (encIn := input)).of_enc_eq (fun _ => rfl)
  let invariant (l : List ℕ) (_ : List ℕ) (v : ℕ) := v ≤ (input l).length
  refine (foldlWith_spec (id' (encIn := input)) (id' (encIn := input))
    (const 0) hstep invariant (fun _ => Nat.zero_le _) ?_
    (length_bits.comp hraw).polyBounded ?_).1
  · intro l consumed state value hp hstate
    have hm : value ∈ l := hp.sublist.subset (by simp)
    have hlen := length_encList_sublist encUnary (List.singleton_sublist.mpr hm)
    have hv : value ≤ (input l).length := by
      simp [input, length_encList, encUnary_apply] at hlen ⊢
      omega
    exact max_le hstate hv
  · intro l consumed v _ hv
    simpa using hv

/-- Size of the decoded formula from its nested lists of unary variable indices. -/
def frontierSourceSize (clauses : List (List ℕ)) : ℕ :=
  clauses.flatten.foldl max 0 + clauses.length + 2

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceSize_computableInPolyTime :
    ComputableInPolyTime frontierSourceSize (encList (encList encUnary)) encUnary := by
  have hm := frontierUnaryMaximum_computableInPolyTime.comp (flatten encUnary)
  exact unary_add' (unary_add' hm (length_list (encList encUnary))) (const 2)

/-- Read the complete aligned bit pairs in a legacy CNF word. -/
def frontierCNFTokens (w : List Bool) : List (Bool × Bool) :=
  (List.range (w.length / 2)).map fun i =>
    (w[2 * i]?.getD false, w[2 * i + 1]?.getD false)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCNFTokens_computableInPolyTime :
    ComputableInPolyTime frontierCNFTokens encBits (encList (encPair encBool encBool)) := by
  have hw := fst encBits encUnary
  have hi := unary_mul' (const 2) (snd encBits encUnary)
  have ha := optionGetDWithInput (bitsGetElem? hw hi) (const false)
  have hb := optionGetDWithInput (bitsGetElem? hw (unary_add' hi (const 1))) (const false)
  exact mapWithInput (f := fun (w : List Bool) (i : ℕ) =>
    (w[2 * i]?.getD false, w[2 * i + 1]?.getD false))
    (range.comp (unary_div' length_bits (const 2))) (ha.prod hb)

theorem frontierCNFTokens_cons (a b : Bool) (w : List Bool) :
    frontierCNFTokens (a :: b :: w) = (a, b) :: frontierCNFTokens w := by
  have hn : (a :: b :: w).length / 2 = w.length / 2 + 1 := by simp; omega
  simp only [frontierCNFTokens, hn, List.range_succ_eq_map (n := w.length / 2),
    List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  have h₁ : 2 * i.succ = (2 * i + 1).succ := by omega
  have h₂ : 2 * i.succ + 1 = (2 * i + 1 + 1).succ := by omega
  simp only [Function.comp_apply, h₁, h₂, Nat.add_one, List.getElem?_cons_succ]

/-- The token reader inverts serialization even when different token types are adjacent. -/
theorem frontierCNFTokens_flatMap (tokens : List (Bool × Bool)) :
    frontierCNFTokens (tokens.flatMap fun t => [t.1, t.2]) = tokens := by
  induction tokens with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨a, b⟩
    change frontierCNFTokens (a :: b :: _) = _
    rw [frontierCNFTokens_cons]
    exact congrArg (List.cons (a, b)) ih

theorem frontierCNFTokens_reassemble (w : List Bool) (he : w.length % 2 = 0) :
    (frontierCNFTokens w).flatMap (fun t => [t.1, t.2]) = w := by
  match w with
  | [] => rfl
  | [_] => simp at he
  | a :: b :: rest =>
    rw [frontierCNFTokens_cons, List.flatMap_cons]
    have hrest : rest.length % 2 = 0 := by
      simp only [List.length_cons] at he
      omega
    rw [frontierCNFTokens_reassemble rest hrest]
    rfl

abbrev FrontierCNFClause := List (Bool × ℕ)

/-- Parser state, with the literal and clause accumulators stored in reverse order. -/
abbrev FrontierCNFState := Option ((Option (Bool × ℕ)) × FrontierCNFClause × List FrontierCNFClause)

def frontierCNFStep (state : FrontierCNFState) (token : Bool × Bool) : FrontierCNFState :=
  match state with
  | none => none
  | some (pending, clause, clauses) =>
    match token, pending with
    | (false, false), none => some (some (false, 0), clause, clauses)
    | (true, true), none => some (some (true, 0), clause, clauses)
    | (true, true), some (sign, index) => some (some (sign, index + 1), clause, clauses)
    | (false, true), some lit => some (none, lit :: clause, clauses)
    | (true, false), none =>
      if clause.length = 3 then some (none, [], clause.reverse :: clauses) else none
    | _, _ => none

open Turing.MultiTapeTM in
/-- Encode a pending literal with the framing it will have in the clause list. -/
def frontierCNFStateEncoding : FrontierCNFState ↪ List Bool :=
  let lit := encPair encBool encUnary
  let clause := encList lit
  encOption (encPair (encOption (encFramed lit)) (encPair clause (encList clause)))

open Turing.MultiTapeTM in
theorem frontierCNFStep_length (state : FrontierCNFState) (token : Bool × Bool) :
    (frontierCNFStateEncoding (frontierCNFStep state token)).length ≤
      (frontierCNFStateEncoding state).length + 16 := by
  rcases state with _ | ⟨pending, clause, clauses⟩
  · simp [frontierCNFStep, frontierCNFStateEncoding]
  rcases token with ⟨a, b⟩
  rcases pending with _ | ⟨sign, index⟩
  all_goals
    cases a <;> cases b <;> simp only [frontierCNFStep]
    all_goals
      (try split) <;>
        simp [frontierCNFStateEncoding, Turing.MultiTapeTM.encUnary_apply, encBool_apply] <;> omega

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCNFStep_computableInPolyTime :
    ComputableInPolyTime (fun p : FrontierCNFState × (Bool × Bool) => frontierCNFStep p.1 p.2)
      (encPair frontierCNFStateEncoding (encPair encBool encBool)) frontierCNFStateEncoding := by
  let lit := Turing.MultiTapeTM.encPair encBool encUnary
  let pending := encOption (encFramed lit)
  let clause := encList lit
  let clauses := encList clause
  let payload := Turing.MultiTapeTM.encPair pending (Turing.MultiTapeTM.encPair clause clauses)
  let token := Turing.MultiTapeTM.encPair encBool encBool
  let input := Turing.MultiTapeTM.encPair frontierCNFStateEncoding token
  let branch := Turing.MultiTapeTM.encPair input payload
  have hframe : ComputableInPolyTime (fun l : Bool × ℕ => l) lit (encFramed lit) := by
    have hin := of_eq (f := fun l => lit l) (encIn := lit) (encOut := encBits) fun _ => rfl
    exact (ComputableInPolyTime.frame.comp hin).of_enc_eq fun _ => rfl
  have hunframe : ComputableInPolyTime (fun l : Bool × ℕ => l) (encFramed lit) lit := by
    have hin := of_eq (f := fun l => Turing.MultiTapeTM.frame (lit l))
      (encIn := encFramed lit) (encOut := encBits) fun _ => rfl
    exact (ComputableInPolyTime.unframe.comp hin).of_enc_eq fun l => by simp
  have hstart : ComputableInPolyTime (fun b => (b, 0)) encBool (encFramed lit) :=
    hframe.comp (id'.prod (const 0))
  have hdata := snd input payload
  have hp := hdata.fst'
  have hc := hdata.snd'.fst'
  have hs := hdata.snd'.snd'
  have ht := (fst input payload).snd'
  have htest (a b : Bool) := (of_finite (encIn := token) (encOut := encBool)
    (fun t : Bool × Bool => t == (a, b))).comp ht
  have hnone : ComputableInPolyTime (fun _ : _ => (none : FrontierCNFState)) branch
      frontierCNFStateEncoding := const none
  have hmake := optionSome payload
  have hnew (b : Bool) := hmake.comp
    ((optionSome (encFramed lit) |>.comp (hstart.comp (const b))).prod (hc.prod hs))
  have hclose := hmake.comp ((const (none : Option (Bool × ℕ))).prod
    ((const ([] : FrontierCNFClause)).prod (cons' (listReverseWithInput hc) hs)))
  have hlen := unary_eq' ((length_list lit).comp hc) (const 3)
  have hempty := ite (htest false false) (hnew false)
    (ite (htest true true) (hnew true) (ite (htest true false) (ite hlen hclose hnone) hnone))
  have l := hunframe.comp (snd branch (encFramed lit))
  have hnext := hframe.comp (l.fst'.prod (unary_add' l.snd' (const 1)))
  have he := fst branch (encFramed lit)
  have hmore := hmake.comp ((optionSome (encFramed lit) |>.comp hnext).prod
    ((hc.comp he).prod (hs.comp he)))
  have hpush := hmake.comp ((const (none : Option (Bool × ℕ))).prod
    ((cons' l (hc.comp he)).prod (hs.comp he)))
  have hpending := ite ((htest true true).comp he) hmore
    (ite ((htest false true).comp he) hpush (const (none : FrontierCNFState)))
  have elimPair {α β γ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
      {ec : γ ↪ List Bool} {v : α → Option β} {fallback : α → γ} {body : α × β → γ}
      (hv : ComputableInPolyTime v ea (encOption eb))
      (hf : ComputableInPolyTime fallback ea ec)
      (hb : ComputableInPolyTime body (Turing.MultiTapeTM.encPair ea eb) ec) :
      ComputableInPolyTime (fun a => (v a).elim (fallback a) (fun b => body (a, b))) ea ec :=
    optionElimWithInput (body := fun a b => body (a, b)) hv hf hb
  have hbody := elimPair hp hempty hpending
  have h := elimPair (fst frontierCNFStateEncoding token) (const none) hbody
  refine h.of_enc_eq ?_
  rintro ⟨s, a, b⟩
  rcases s with _ | ⟨pending, clause, clauses⟩
  · rfl
  cases a <;> cases b <;> cases pending <;>
    simp [frontierCNFStep, Function.comp_def, Option.elim] <;> rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCNFFold_computableInPolyTime :
    ComputableInPolyTime
      (fun w => (frontierCNFTokens w).foldl frontierCNFStep (some (none, [], [])))
      encBits frontierCNFStateEncoding :=
  foldl_of_bounded_growth frontierCNFTokens_computableInPolyTime
    (const (some (none, [], []))) frontierCNFStep_computableInPolyTime frontierCNFStep_length

/-- Encode a signed unary variable as source tokens. -/
def frontierSignedLiteralTokens (lit : Bool × ℕ) : List (Bool × Bool) :=
  (lit.1, lit.1) :: List.replicate lit.2 (true, true) ++ [(false, true)]

/-- Encode the parsed clauses in source token order. -/
def frontierClauseListTokens (clauses : List FrontierCNFClause) : List (Bool × Bool) :=
  clauses.flatMap fun clause => clause.flatMap frontierSignedLiteralTokens ++ [(true, false)]

/-- Tokens represented by a successful intermediate state. -/
def frontierCNFStateTokens
    (p : (Option (Bool × ℕ)) × FrontierCNFClause × List FrontierCNFClause) :
    List (Bool × Bool) :=
  frontierClauseListTokens p.2.2.reverse ++
    p.2.1.reverse.flatMap frontierSignedLiteralTokens ++
    p.1.elim [] (fun l => (l.1, l.1) :: List.replicate l.2 (true, true))

theorem frontierCNFStep_sound
    {p q : (Option (Bool × ℕ)) × FrontierCNFClause × List FrontierCNFClause}
    {t : Bool × Bool} (h : frontierCNFStep (some p) t = some q)
    (h3 : ∀ c ∈ p.2.2, List.length c = 3) :
    frontierCNFStateTokens q = frontierCNFStateTokens p ++ [t] ∧
      ∀ c ∈ q.2.2, List.length c = 3 := by
  rcases p with ⟨pending, clause, clauses⟩
  dsimp at h3
  rcases t with ⟨a, b⟩
  rcases pending with _ | ⟨sign, index⟩
  all_goals
    cases a <;> cases b <;> simp only [frontierCNFStep] at h
    all_goals
      (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
        subst q <;>
        simp [frontierCNFStateTokens, frontierSignedLiteralTokens, frontierClauseListTokens,
        List.reverse_cons, List.flatMap_append, List.map_append, List.append_assoc,
        List.replicate_succ', *]
  all_goals first
    | exact h3


theorem frontierCNFFold_sound (ts : List (Bool × Bool)) (state : FrontierCNFState)
    {q : (Option (Bool × ℕ)) × FrontierCNFClause × List FrontierCNFClause}
    (h : ts.foldl frontierCNFStep state = some q) :
    ∃ p, state = some p ∧
      ((∀ c ∈ p.2.2, List.length c = 3) →
        frontierCNFStateTokens q = frontierCNFStateTokens p ++ ts ∧
          ∀ c ∈ q.2.2, List.length c = 3) := by
  induction ts generalizing state with
  | nil =>
    exact ⟨q, h, fun h3 => ⟨by simp, h3⟩⟩
  | cons t ts ih =>
    obtain ⟨r, hr, hi⟩ := ih (frontierCNFStep state t) h
    cases state with
    | none => simp [frontierCNFStep] at hr
    | some p =>
      refine ⟨p, rfl, fun hp => ?_⟩
      obtain ⟨ht, h3⟩ := frontierCNFStep_sound hr hp
      obtain ⟨hs, hq⟩ := hi h3
      exact ⟨by rw [hs, ht]; simp [List.append_assoc], hq⟩

/-- Decode complete exact-three clauses, rejecting an odd trailing bit or an unfinished clause. -/
def frontierCNFParse (w : List Bool) : Option (List FrontierCNFClause) :=
  if w.length % 2 = 0 then
    match (frontierCNFTokens w).foldl frontierCNFStep (some (none, [], [])) with
    | some (none, [], clauses) => some clauses.reverse
    | _ => none
  else none

/-- Parsing a source token encoding recovers the clauses exactly when every clause has length three. -/
theorem frontierCNFParse_clauseListTokens (clauses : List FrontierCNFClause) :
    frontierCNFParse ((frontierClauseListTokens clauses).flatMap fun t => [t.1, t.2]) =
      if ∀ c ∈ clauses, c.length = 3 then some clauses else none := by
  classical
  have hnone (ts : List (Bool × Bool)) :
      ts.foldl frontierCNFStep none = none := by
    induction ts with
    | nil => rfl
    | cons t ts ih => exact ih
  have hcount (s : Bool) (n i : ℕ) (c : FrontierCNFClause) (cs : List FrontierCNFClause) :
      (List.replicate n (true, true)).foldl frontierCNFStep (some (some (s, i), c, cs)) =
        some (some (s, i + n), c, cs) := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      simp only [List.replicate_succ, List.foldl_cons, frontierCNFStep, ih]
      rw [Nat.add_right_comm, Nat.add_assoc]
  have hlit (l : Bool × ℕ) (c : FrontierCNFClause) (cs : List FrontierCNFClause) :
      (frontierSignedLiteralTokens l).foldl frontierCNFStep (some (none, c, cs)) =
        some (none, l :: c, cs) := by
    rcases l with ⟨sign, index⟩
    cases sign <;>
      simp [frontierSignedLiteralTokens, List.foldl_append, frontierCNFStep, hcount]
  have hclause (c acc : FrontierCNFClause) (cs : List FrontierCNFClause) :
      (c.flatMap frontierSignedLiteralTokens).foldl frontierCNFStep (some (none, acc, cs)) =
        some (none, c.reverse ++ acc, cs) := by
    induction c generalizing acc with
    | nil => simp
    | cons l c ih =>
      simp only [List.flatMap_cons, List.foldl_append, hlit, ih, List.reverse_cons,
        List.append_assoc, List.singleton_append]
  have hfold (cs acc : List FrontierCNFClause) :
      (frontierClauseListTokens cs).foldl frontierCNFStep (some (none, [], acc)) =
        if ∀ c ∈ cs, c.length = 3 then some (none, [], cs.reverse ++ acc) else none := by
    induction cs generalizing acc with
    | nil => simp [frontierClauseListTokens]
    | cons c cs ih =>
      change ((c.flatMap frontierSignedLiteralTokens ++ [(true, false)]) ++
        frontierClauseListTokens cs).foldl frontierCNFStep (some (none, [], acc)) = _
      by_cases hc : c.length = 3
      · simp [List.foldl_append, hclause, frontierCNFStep, hc, ih, List.append_assoc]
      · simp [List.foldl_append, hclause, frontierCNFStep, hc, hnone]
  have he (ts : List (Bool × Bool)) :
      (ts.flatMap fun t => [t.1, t.2]).length % 2 = 0 := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      omega
  rw [frontierCNFParse, if_pos (he _), frontierCNFTokens_flatMap, hfold]
  by_cases h : ∀ c ∈ clauses, c.length = 3
  · simp only [if_pos h, List.append_nil, List.reverse_reverse]
  · simp only [if_neg h]

theorem frontierCNFParse_token_spec {w : List Bool} {clauses : List FrontierCNFClause}
    (h : frontierCNFParse w = some clauses) :
    w.length % 2 = 0 ∧ frontierClauseListTokens clauses = frontierCNFTokens w ∧
      ∀ c ∈ clauses, c.length = 3 := by
  unfold frontierCNFParse at h
  split at h
  · rename_i he
    split at h
    · rename_i acc hfold
      obtain ⟨p, hp, hi⟩ := frontierCNFFold_sound _ _ hfold
      simp only [Option.some.injEq] at hp h
      subst p
      subst clauses
      obtain ⟨ht, h3⟩ := hi (by simp)
      exact ⟨he, by simpa [frontierCNFStateTokens, frontierClauseListTokens] using ht,
        fun c hc => h3 c (by simpa using hc)⟩
    · contradiction
  · contradiction

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCNFParse_computableInPolyTime :
    ComputableInPolyTime frontierCNFParse encBits
      (encOption (encList (encList (Turing.MultiTapeTM.encPair encBool encUnary)))) := by
  let lit := Turing.MultiTapeTM.encPair encBool encUnary
  let pending := encOption (encFramed lit)
  let clause := encList lit
  let clauses := encList clause
  let payload := Turing.MultiTapeTM.encPair pending (Turing.MultiTapeTM.encPair clause clauses)
  let branch := Turing.MultiTapeTM.encPair encBits payload
  have hdata := snd encBits payload
  have hclause := hdata.snd'.fst'
  have hclauses := hdata.snd'.snd'
  have hnone : ComputableInPolyTime (fun _ : _ => (none : Option (List FrontierCNFClause)))
      branch (encOption clauses) := const none
  have hfinish := (optionSome clauses).comp (listReverseWithInput hclauses)
  have hbody := ite (optionIsSome hdata.fst') hnone
    (ite ((listIsEmpty' lit).comp hclause) hfinish hnone)
  have hparsed := optionElimWithInput
    (body := fun _ (p : (Option (Bool × ℕ)) × FrontierCNFClause × List FrontierCNFClause) =>
      if p.1.isSome then none else if p.2.1.isEmpty then some p.2.2.reverse else none)
    frontierCNFFold_computableInPolyTime (const none) hbody
  have heven := unary_eq' (unary_mod.comp (length_bits.prod (const 2))) (const 0)
  refine (ite heven hparsed (const none)).of_enc_eq ?_
  intro w
  simp only [frontierCNFParse, Function.comp_apply, decide_eq_true_eq]
  split
  · rename_i hw
    cases (frontierCNFTokens w).foldl frontierCNFStep (some (none, [], [])) with
    | none => rfl
    | some p =>
      rcases p with ⟨pending, clause, clauses⟩
      cases pending <;> cases clause <;> rfl
  · rfl

/-- Read the size directly from a serialized exact-three source formula. -/
def frontierCNFSourceSize (w : List Bool) : Option ℕ :=
  (frontierCNFParse w).map fun clauses =>
    frontierSourceSize (clauses.map fun clause => clause.map Prod.snd)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCNFSourceSize_computableInPolyTime :
    ComputableInPolyTime frontierCNFSourceSize encBits (encOption encUnary) := by
  have hvars := map (map (snd encBool encUnary))
  have hsize := frontierSourceSize_computableInPolyTime.comp hvars
  exact optionMapWithInput (f := fun _ clauses =>
    frontierSourceSize (clauses.map fun clause => clause.map Prod.snd))
    frontierCNFParse_computableInPolyTime (hsize.comp (snd _ _))

/-- The decoded clauses in layout order, including the leading tautology or rejecting fallback. -/
def frontierLayoutClauses (w : List Bool) : List FrontierCNFClause :=
  (frontierCNFParse w).elim
    [[(true, 0), (true, 0), (true, 0)], [(false, 0), (false, 0), (false, 0)]]
    (fun clauses => [(true, 0), (false, 0), (true, 0)] :: clauses)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierLayoutClauses_computableInPolyTime :
    ComputableInPolyTime frontierLayoutClauses encBits
      (encList (encList (Turing.MultiTapeTM.encPair encBool encUnary))) := by
  exact optionElimWithInput (body := fun _ clauses => [(true, 0), (false, 0), (true, 0)] :: clauses)
    frontierCNFParse_computableInPolyTime (const _)
    (cons' (const _) (snd _ _))


/-- Number of variable blocks in the layout, including the block for variable zero. -/
def frontierLayoutNumVars (w : List Bool) : ℕ :=
  ((frontierLayoutClauses w).map (List.map Prod.snd)).flatten.foldl max 0 + 1

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierLayoutNumVars_computableInPolyTime :
    ComputableInPolyTime frontierLayoutNumVars encBits encUnary := by
  have hv := (map (map (snd encBool encUnary))).comp frontierLayoutClauses_computableInPolyTime
  have hm := frontierUnaryMaximum_computableInPolyTime.comp ((flatten encUnary).comp hv)
  exact unary_add' hm (const 1)


/-- Interpret the source layout's literals in Frontier's variable-first CNF format. -/
def frontierLayoutCNF (w : List Bool) : Cslib.Logic.PL.CNF ℕ :=
  (frontierLayoutClauses w).map (List.map Prod.swap)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierLayoutCNF_computableInPolyTime :
    ComputableInPolyTime frontierLayoutCNF encBits (Cslib.Logic.PL.encCNFOver encUnary) := by
  have hswap := (snd encBool encUnary).prod (fst encBool encUnary)
  exact (map (map hswap)).comp frontierLayoutClauses_computableInPolyTime

/-- The satisfiable inputs under the verifier's existing source bit layout. -/
def frontierThreeSATLanguage : Set (List Bool) := {w | (frontierLayoutCNF w).Satisfiable}


/-- Use the size of the rejecting layout (one variable and two clauses) on malformed input. -/
def frontierTotalSourceSize (w : List Bool) : ℕ :=
  (frontierCNFSourceSize w).getD 3

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierTotalSourceSize_computableInPolyTime :
    ComputableInPolyTime frontierTotalSourceSize encBits encUnary :=
  optionGetDWithInput frontierCNFSourceSize_computableInPolyTime (const 3)

/-- The source size in unary, using the rejecting layout's size for malformed inputs. -/
def sourceSizeRuler (z : List Bool) : List Bool :=
  List.replicate (frontierTotalSourceSize z) true

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceSizeRuler_computableInPolyTime :
    ComputableInPolyTime sourceSizeRuler encBits encBits :=
  (bitsReplicate true).comp frontierTotalSourceSize_computableInPolyTime

/-- Prepend a tautological clause to a valid input, or encode the rejecting layout. -/
def encodedSourceCNF (z : List Bool) : List Bool :=
  if (frontierCNFParse z).isSome then
    (frontierClauseListTokens [[(true, 0), (false, 0), (true, 0)]]).flatMap
      (fun t => [t.1, t.2]) ++ z
  else
    (frontierClauseListTokens
      [[(true, 0), (true, 0), (true, 0)], [(false, 0), (false, 0), (false, 0)]]).flatMap
        (fun t => [t.1, t.2])

theorem encodedSourceCNF_eq_layoutTokens (z : List Bool) :
    encodedSourceCNF z =
      (frontierClauseListTokens (frontierLayoutClauses z)).flatMap (fun t => [t.1, t.2]) := by
  cases hp : frontierCNFParse z with
  | none => simp [encodedSourceCNF, frontierLayoutClauses, hp]
  | some clauses =>
    obtain ⟨he, ht, _⟩ := frontierCNFParse_token_spec hp
    simp only [encodedSourceCNF, frontierLayoutClauses, hp, Option.isSome_some,
      Option.elim_some, ite_true]
    let headTokens := frontierClauseListTokens [[(true, 0), (false, 0), (true, 0)]]
    change headTokens.flatMap _ ++ z = (headTokens ++ frontierClauseListTokens clauses).flatMap _
    rw [List.flatMap_append, ht, frontierCNFTokens_reassemble z he]

theorem encodedSourceCNF_length_le (z : List Bool) :
    (encodedSourceCNF z).length ≤ z.length + 28 := by
  unfold encodedSourceCNF
  split
  · rw [List.length_append]
    calc
      14 + z.length ≤ 28 + z.length := Nat.add_le_add_right (by decide) _
      _ = z.length + 28 := Nat.add_comm _ _
  · exact Nat.le_add_left 28 z.length

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem encodedSourceCNF_computableInPolyTime :
    ComputableInPolyTime encodedSourceCNF encBits encBits := by
  exact (ComputableInPolyTime.ite (optionIsSome frontierCNFParse_computableInPolyTime)
    (bitsAppend (const _) (ComputableInPolyTime.id' (encIn := encBits))) (const _)).of_enc_eq
      (fun _ => rfl)

end PCP.HarshaSudan
