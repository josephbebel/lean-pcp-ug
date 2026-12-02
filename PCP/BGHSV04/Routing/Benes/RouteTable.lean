import PCP.BGHSV04.Routing.Benes.Coloring

namespace PCP.BGHSV04
section

/-!
# The directed Beneš route table

The coloring lemmas of `PCP.BGHSV04.Routing.Benes.Coloring` identify the two subnetworks used by
the Beneš permutation-routing argument.  This file defines the stage graph of the directed Beneš
network on `n`-bit words, with `2n - 1` stages that flip the coordinates `0, 1, …, n - 1, …, 1, 0`
in turn, and constructs a route table by induction on `n`.
`exists_benes_edgeDisjointRouteTable` shows that the routes realize a prescribed permutation and
that no edge is used by two routes.
-/

/-- The coordinate switched at stage `s` of the `2n - 1`-stage Beneš network: `s` for `s < n`, and
`2n - 2 - s` afterwards. -/
def benesStageCoordinate {n : ℕ} (hN : 0 < n) (s : Fin (2 * n - 1)) : Fin n :=
  if hs : s.1 < n then ⟨s.1, hs⟩ else ⟨2 * n - 2 - s.1, by omega⟩

/-- The edge of stage `s` taken with switch bit `b`: flip the coordinate `benesStageCoordinate hN s`
of `x` if `b` is `true`, keep `x` otherwise. -/
def benesStageStep {n : ℕ} (hN : 0 < n) (s : Fin (2 * n - 1))
    (b : Bool) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x (benesStageCoordinate hN s)
    (if b then !(x (benesStageCoordinate hN s)) else x (benesStageCoordinate hN s))

lemma benesStageStep_apply {n : ℕ} (hN : 0 < n) (s : Fin (2 * n - 1))
    (b : Bool) (x : Fin n → Bool) (q : Fin n) :
    benesStageStep hN s b x q =
      if q = benesStageCoordinate hN s then
        if b then !(x q) else x q else x q := by
  by_cases hq : q = benesStageCoordinate hN s
  · subst q
    cases b <;> simp [benesStageStep]
  · simp [benesStageStep, hq]

lemma benesStageCoordinate_succ {n : ℕ} (hN : 0 < n)
    (s : Fin (2 * n - 1)) :
    benesStageCoordinate (n := n + 1) (by omega)
        ⟨s.1 + 1, by omega⟩ =
      Fin.succ (benesStageCoordinate hN s) := by
  apply Fin.ext
  by_cases hs : s.1 < n
  · have hs' : s.1 + 1 < n + 1 := by omega
    simp [benesStageCoordinate, hs, hs']
  · have hs' : ¬ s.1 + 1 < n + 1 := by omega
    simp [benesStageCoordinate, hs, hs']
    omega

lemma benesStageStep_succ_cons {n : ℕ} (hN : 0 < n)
    (s : Fin (2 * n - 1)) (b : Bool) (a : Bool) (x : Fin n → Bool) :
    benesStageStep (n := n + 1) (by omega) ⟨s.1 + 1, by omega⟩ b (Fin.cons a x) =
      Fin.cons a (benesStageStep hN s b x) := by
  funext q
  refine Fin.cases ?_ (fun i => ?_) q
  · change benesStageStep (n := n + 1) (by omega)
      ⟨s.1 + 1, by omega⟩ b (Fin.cons a x) 0 =
      (Fin.cons (α := fun _ : Fin (n + 1) => Bool)
        a (benesStageStep hN s b x)) 0
    rw [benesStageStep_apply]
    have hcoord : (0 : Fin (n + 1)) ≠
        benesStageCoordinate (n := n + 1) (by omega) ⟨s.1 + 1, by omega⟩ := by
      rw [benesStageCoordinate_succ hN s]
      intro h
      have hval := congrArg Fin.val h
      simp at hval
    simp [hcoord]
  · change benesStageStep (n := n + 1) (by omega)
      ⟨s.1 + 1, by omega⟩ b (Fin.cons a x) i.succ =
      benesStageStep hN s b x i
    rw [benesStageStep_apply (n := n + 1) (by omega)
      ⟨s.1 + 1, by omega⟩ b (Fin.cons a x) i.succ,
      benesStageStep_apply hN s b x i, benesStageCoordinate_succ hN s]
    simp

/-- The vertex reached from `x` after the first `k` stages, following the switch bits `branch`. -/
def benesStageWalk {n : ℕ} (hN : 0 < n) :
    (k : ℕ) → k ≤ 2 * n - 1 → (Fin k → Bool) → (Fin n → Bool) → (Fin n → Bool)
  | 0, _, _, x => x
  | k + 1, hk, branch, x =>
      benesStageStep hN ⟨k, by omega⟩ (branch ⟨k, by omega⟩)
        (benesStageWalk hN k (by omega)
          (fun i => branch i.castSucc) x)

/-- The vertex at which the route from `x` enters stage `s`. -/
def benesStagePrefix {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) (s : Fin (2 * n - 1)) : Fin n → Bool :=
  benesStageWalk hN s.1 (by omega) (fun i => route x ⟨i.1, by omega⟩) x

/-- The edge used at stage `s` by the route from `x`: the stage, the vertex entering it, and the
switch bit. -/
def benesRouteEdge {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) (s : Fin (2 * n - 1)) :
    (Fin (2 * n - 1) × (Fin n → Bool)) × Bool :=
  ((s, benesStagePrefix hN route x s), route x s)

lemma benesStagePrefix_step {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) (s : Fin (2 * n - 1)) :
    benesStageStep hN s (route x s) (benesStagePrefix hN route x s) =
      benesStageWalk hN (s.1 + 1) (by omega)
        (fun i => route x ⟨i.1, by omega⟩) x := by
  simp [benesStagePrefix, benesStageWalk]

/-- The switch bit that turns bit `a` into bit `b`: `false` if they are equal, `true` otherwise. -/
def benesToggleBranch (a b : Bool) : Bool :=
  if a = b then false else true

/-- The switch sequence with `first` prepended. -/
def benesShiftBranch {k : ℕ} (first : Bool) (branch : Fin k → Bool) :
    Fin (k + 1) → Bool :=
  Fin.cases first (fun i => branch i)

lemma benesShiftBranch_castSucc {k : ℕ} (first : Bool)
    (branch : Fin (k + 1) → Bool) :
    (fun i : Fin (k + 1) => benesShiftBranch first branch i.castSucc) =
      benesShiftBranch first (fun i : Fin k => branch i.castSucc) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

lemma benesStageWalk_succ_cons {n : ℕ} (hN : 0 < n)
    (k : ℕ) (hk : k ≤ 2 * n - 1) (a b : Bool)
    (branch : Fin k → Bool) (x : Fin n → Bool) :
    benesStageWalk (n := n + 1) (by omega) (k + 1) (by omega)
      (benesShiftBranch (benesToggleBranch a b) branch) (Fin.cons a x) =
      Fin.cons b (benesStageWalk hN k hk branch x) := by
  induction k with
  | zero =>
      change benesStageStep (n := n + 1) (by omega) ⟨0, by omega⟩
          (benesToggleBranch a b) (Fin.cons a x) = Fin.cons b x
      funext q
      refine Fin.cases ?_ (fun i => ?_) q
      · simp [benesStageStep, benesStageCoordinate, benesToggleBranch]
        by_cases hab : a = b
        · simp [hab]
        · cases a <;> cases b <;> simp_all
      · simp [benesStageStep, benesStageCoordinate]
  | succ k ih =>
      change benesStageStep (n := n + 1) (by omega) ⟨k + 1, by omega⟩
          (benesShiftBranch (benesToggleBranch a b) branch ⟨k + 1, by omega⟩)
          (benesStageWalk (n := n + 1) (by omega) (k + 1) (by omega)
            (fun i => benesShiftBranch (benesToggleBranch a b) branch i.castSucc)
            (Fin.cons a x)) =
        Fin.cons b
          (benesStageStep hN ⟨k, by omega⟩ (branch ⟨k, by omega⟩)
            (benesStageWalk hN k (by omega)
              (fun i => branch i.castSucc) x))
      rw [benesShiftBranch_castSucc]
      rw [ih (by omega) (fun i => branch i.castSucc)]
      have hbranch :
          benesShiftBranch (benesToggleBranch a b) branch
              ⟨k + 1, by omega⟩ = branch ⟨k, by omega⟩ := by
        rfl
      rw [hbranch]
      simpa using benesStageStep_succ_cons hN ⟨k, by omega⟩
        (branch ⟨k, by omega⟩) b
        (benesStageWalk hN k (by omega)
          (fun i => branch i.castSucc) x)

lemma benesStageStep_zero_cons_toggle {n : ℕ} (hN : 0 < n)
    (a b : Bool) (x : Fin n → Bool) :
    benesStageStep (n := n + 1) (by omega) ⟨2 * n, by omega⟩
        (benesToggleBranch a b) (Fin.cons b x) = Fin.cons a x := by
  funext q
  refine Fin.cases ?_ (fun i => ?_) q
  · change benesStageStep (n := n + 1) (by omega) ⟨2 * n, by omega⟩
      (benesToggleBranch a b) (Fin.cons b x) 0 = a
    rw [benesStageStep_apply]
    have hcoord : (0 : Fin (n + 1)) =
        benesStageCoordinate (n := n + 1) (by omega) ⟨2 * n, by omega⟩ := by
      have hlt : ¬ 2 * n ≤ n := by omega
      simp [benesStageCoordinate, hlt]
      omega
    rw [← hcoord]
    simp [benesToggleBranch]
    by_cases hab : a = b
    · simp [hab]
    · cases a <;> cases b <;> simp_all
  · change benesStageStep (n := n + 1) (by omega) ⟨2 * n, by omega⟩
      (benesToggleBranch a b) (Fin.cons b x) i.succ = x i
    rw [benesStageStep_apply]
    have hcoord : (0 : Fin (n + 1)) =
        benesStageCoordinate (n := n + 1) (by omega) ⟨2 * n, by omega⟩ := by
      have hlt : ¬ 2 * n ≤ n := by omega
      simp [benesStageCoordinate, hlt]
      omega
    rw [← hcoord]
    simp

lemma benesStageStep_zero_cons_toggle_rev {n : ℕ} (hN : 0 < n)
    (a b : Bool) (x : Fin n → Bool) :
    benesStageStep (n := n + 1) (by omega) ⟨2 * n, by omega⟩
        (benesToggleBranch a b) (Fin.cons a x) = Fin.cons b x := by
  funext q
  refine Fin.cases ?_ (fun i => ?_) q
  · change benesStageStep (n := n + 1) (by omega) ⟨2 * n, by omega⟩
      (benesToggleBranch a b) (Fin.cons a x) 0 = b
    rw [benesStageStep_apply]
    have hcoord : (0 : Fin (n + 1)) =
        benesStageCoordinate (n := n + 1) (by omega) ⟨2 * n, by omega⟩ := by
      have hlt : ¬ 2 * n ≤ n := by omega
      simp [benesStageCoordinate, hlt]
      omega
    rw [← hcoord]
    simp [benesToggleBranch]
    by_cases hab : a = b
    · simp [hab]
    · cases a <;> cases b <;> simp_all
  · change benesStageStep (n := n + 1) (by omega) ⟨2 * n, by omega⟩
      (benesToggleBranch a b) (Fin.cons a x) i.succ = x i
    rw [benesStageStep_apply]
    have hcoord : (0 : Fin (n + 1)) =
        benesStageCoordinate (n := n + 1) (by omega) ⟨2 * n, by omega⟩ := by
      have hlt : ¬ 2 * n ≤ n := by omega
      simp [benesStageCoordinate, hlt]
      omega
    rw [← hcoord]
    simp

lemma benesStageStep_involutive {n : ℕ} (hN : 0 < n)
    (s : Fin (2 * n - 1)) (b : Bool) :
    Function.Involutive (benesStageStep hN s b) := by
  intro x
  funext q
  by_cases hq : q = benesStageCoordinate hN s
  · subst q
    cases b <;> simp [benesStageStep]
  · simp [benesStageStep, hq]

/-- The recursive route on `n + 1`-bit words: the first stage sets the first bit to the color `c x`,
the middle stages follow the subnetwork route `subroute (c x)` on the remaining `n` bits, and the
last stage sets the first bit to that of `p x`. -/
def benesRecursiveRoute {n : ℕ}
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (c : (Fin (n + 1) → Bool) → Bool)
    (subroute : Bool → (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin (n + 1) → Bool) (s : Fin (2 * (n + 1) - 1)) : Bool :=
  if hs : s.1 = 0 then
    benesToggleBranch (x 0) (c x)
  else if hlast : s.1 = 2 * n then
    benesToggleBranch ((p x) 0) (c x)
  else
    subroute (c x) (Fin.tail x) ⟨s.1 - 1, by omega⟩

lemma benesStageWalk_cast {n : ℕ} (hN : 0 < n)
    {a b : ℕ} (hab : a = b) (ha : a ≤ 2 * n - 1) (hb : b ≤ 2 * n - 1)
    (branch : Fin a → Bool) (x : Fin n → Bool) :
    benesStageWalk hN b hb (fun i => branch (Fin.cast hab.symm i)) x =
      benesStageWalk hN a ha branch x := by
  subst b
  simp

lemma benesRecursiveRoute_prefix_internal {n : ℕ} (hN : 0 < n)
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (c : (Fin (n + 1) → Bool) → Bool)
    (subroute : Bool → (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin (n + 1) → Bool) (j : Fin (2 * n - 1)) :
    benesStagePrefix (n := n + 1) (by omega)
        (fun _y s => benesRecursiveRoute p c subroute x s) x
        ⟨j.1 + 1, by omega⟩ =
      Fin.cons (c x)
        (benesStageWalk hN j.1 (by omega)
          (fun i => subroute (c x) (Fin.tail x) ⟨i.1, by omega⟩) (Fin.tail x)) := by
  have hprefix :
      (fun i : Fin (j.1 + 1) =>
        benesRecursiveRoute p c subroute x ⟨i.1, by omega⟩) =
        benesShiftBranch (benesToggleBranch (x 0) (c x))
          (fun i : Fin j.1 => subroute (c x) (Fin.tail x) ⟨i.1, by omega⟩) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [benesRecursiveRoute, benesShiftBranch]
    · simp [benesRecursiveRoute, benesShiftBranch]
      have hj : j.1 < 2 * n - 1 := j.isLt
      have hk : k.1 < j.1 := k.isLt
      have hlast : ¬ k.1 + 1 = 2 * n := by omega
      simp [  hlast]
  simp only [benesStagePrefix]
  rw [hprefix]
  simpa only [Fin.cons_self_tail] using benesStageWalk_succ_cons hN j.1 (by omega)
    (x 0) (c x)
    (fun i : Fin j.1 => subroute (c x) (Fin.tail x) ⟨i.1, by omega⟩)
    (Fin.tail x)

lemma benesRecursiveRoute_endpoint {n : ℕ} (hN : 0 < n)
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (c d : (Fin (n + 1) → Bool) → Bool)
    (hp : ∀ x, d (p x) = c x)
    (hc : ∀ x, c (benesHeadTwin x) = ! c x)
    (hd : ∀ x, d (benesHeadTwin x) = ! d x)
    (subroute : Bool → (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (hsub : ∀ b y,
      benesStageWalk hN (2 * n - 1) (by omega) (subroute b y) y =
        benesWordInducedFiberPermutation p c d hp hc hd b y) :
    ∀ x, benesStageWalk (n := n + 1) (by omega) (2 * (n + 1) - 1) (by omega)
      (fun s => benesRecursiveRoute p c subroute x s) x = p x := by
  intro x
  have hprefix :
      (fun i : Fin (2 * n - 1 + 1) =>
        benesRecursiveRoute p c subroute x ⟨i.1, by omega⟩) =
        benesShiftBranch (benesToggleBranch (x 0) (c x))
          (subroute (c x) (Fin.tail x)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [benesRecursiveRoute, benesShiftBranch]
    · simp [benesRecursiveRoute, benesShiftBranch]
      omega
  have hfirst :
      benesStageWalk (n := n + 1) (by omega) (2 * n - 1 + 1) (by omega)
          (fun i => benesRecursiveRoute p c subroute x ⟨i.1, by omega⟩) x =
        Fin.cons (c x)
          (benesStageWalk hN (2 * n - 1) (by omega)
            (subroute (c x) (Fin.tail x)) (Fin.tail x)) := by
    rw [hprefix]
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ 2 * n), Fin.cons_self_tail] using
      benesStageWalk_succ_cons hN (2 * n - 1) (by omega)
        (x 0) (c x) (subroute (c x) (Fin.tail x)) (Fin.tail x)
  have hfirst2 :
      benesStageWalk (n := n + 1) (by omega) (2 * n) (by omega)
          (fun i => benesRecursiveRoute p c subroute x ⟨i.1, by omega⟩) x =
        Fin.cons (c x)
          (benesStageWalk hN (2 * n - 1) (by omega)
            (subroute (c x) (Fin.tail x)) (Fin.tail x)) := by
    have hlen : 2 * n - 1 + 1 = 2 * n := by omega
    have hcast := benesStageWalk_cast (n := n + 1) (by omega) hlen
      (by omega) (by omega)
      (fun i => benesRecursiveRoute p c subroute x ⟨i.1, by omega⟩) x
    rw [← hcast] at hfirst
    simpa [Fin.cast] using hfirst
  have hsubroute := hsub (c x) (Fin.tail x)
  rw [hsubroute] at hfirst
  have hlast :
      benesRecursiveRoute p c subroute x ⟨2 * n, by omega⟩ =
      benesToggleBranch ((p x) 0) (c x) := by
    have hzero : ¬ (2 * n : ℕ) = 0 := by omega
    simp [benesRecursiveRoute, hzero]
  change benesStageStep (n := n + 1) (by omega) ⟨2 * n, by omega⟩
      (benesRecursiveRoute p c subroute x ⟨2 * n, by omega⟩)
      (benesStageWalk (n := n + 1) (by omega) (2 * n) (by omega)
        (fun i => benesRecursiveRoute p c subroute x ⟨i.1, by omega⟩) x) = p x
  rw [hlast, hfirst2]
  rw [hsubroute]
  rw [benesStageStep_zero_cons_toggle hN ((p x) 0) (c x)
    (benesWordInducedFiberPermutation p c d hp hc hd (c x) (Fin.tail (x : Fin (n + 1) → Bool)))]
  have htail := benesWordInducedFiberPermutation_tail_apply p c d hp hc hd (c x)
    ⟨x, rfl⟩
  rw [htail]
  exact Fin.cons_self_tail (p x)

lemma benesRecursiveRoute_edge_injective {n : ℕ} (hN : 0 < n)
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (c d : (Fin (n + 1) → Bool) → Bool)
    (hp : ∀ x, d (p x) = c x)
    (hc : ∀ x, c (benesHeadTwin x) = ! c x)
    (hd : ∀ x, d (benesHeadTwin x) = ! d x)
    (subroute : Bool → (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (hsub : ∀ b y,
      benesStageWalk hN (2 * n - 1) (by omega) (subroute b y) y =
        benesWordInducedFiberPermutation p c d hp hc hd b y)
    (hsub_inj : ∀ b, Function.Injective (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
      benesRouteEdge hN (fun y s => subroute b y s) z.1 z.2)) :
    Function.Injective (fun z : (Fin (n + 1) → Bool) × Fin (2 * (n + 1) - 1) =>
      benesRouteEdge (n := n + 1) (by omega)
        (fun x s => benesRecursiveRoute p c subroute x s) z.1 z.2) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  have hstage : s = t := by
    exact congrArg
      (fun e : ((Fin (2 * (n + 1) - 1) × (Fin (n + 1) → Bool)) × Bool) => e.1.1) h
  subst t
  have hvertex :
      benesStagePrefix (n := n + 1) (by omega)
          (fun u r => benesRecursiveRoute p c subroute u r) x s =
        benesStagePrefix (n := n + 1) (by omega)
          (fun u r => benesRecursiveRoute p c subroute u r) y s := by
    have hv := congrArg
      (fun e : ((Fin (2 * (n + 1) - 1) × (Fin (n + 1) → Bool)) × Bool) => e.1.2) h
    simpa only [benesRouteEdge] using hv
  have hbranch : benesRecursiveRoute p c subroute x s =
      benesRecursiveRoute p c subroute y s := by
    have hb := congrArg
      (fun e : ((Fin (2 * (n + 1) - 1) × (Fin (n + 1) → Bool)) × Bool) => e.2) h
    simpa only [benesRouteEdge] using hb
  by_cases hs0 : s.1 = 0
  · have hxy : x = y := by
      have hs_eq : s = (⟨0, by omega⟩ : Fin (2 * (n + 1) - 1)) := by
        apply Fin.ext
        simpa using hs0
      rw [hs_eq] at hvertex
      simpa [benesStagePrefix, benesStageWalk] using hvertex
    subst y
    rfl
  · by_cases hslast : s.1 = 2 * n
    · have hstepx :
          benesStageStep (n := n + 1) (by omega) ⟨2 * n, by omega⟩
              (benesRecursiveRoute p c subroute x ⟨2 * n, by omega⟩)
              (benesStagePrefix (n := n + 1) (by omega)
                (fun _u r => benesRecursiveRoute p c subroute x r) x
                ⟨2 * n, by omega⟩) = p x := by
        have hx := benesRecursiveRoute_endpoint hN p c d hp hc hd subroute hsub x
        change benesStageStep (n := n + 1) (by omega) ⟨2 * n, by omega⟩
            (benesRecursiveRoute p c subroute x ⟨2 * n, by omega⟩)
            (benesStagePrefix (n := n + 1) (by omega)
              (fun _u r => benesRecursiveRoute p c subroute x r) x
              ⟨2 * n, by omega⟩) = p x at hx
        exact hx
      have hstepy :
          benesStageStep (n := n + 1) (by omega) ⟨2 * n, by omega⟩
              (benesRecursiveRoute p c subroute y ⟨2 * n, by omega⟩)
              (benesStagePrefix (n := n + 1) (by omega)
                (fun _u r => benesRecursiveRoute p c subroute y r) y
                ⟨2 * n, by omega⟩) = p y := by
        have hy := benesRecursiveRoute_endpoint hN p c d hp hc hd subroute hsub y
        change benesStageStep (n := n + 1) (by omega) ⟨2 * n, by omega⟩
            (benesRecursiveRoute p c subroute y ⟨2 * n, by omega⟩)
            (benesStagePrefix (n := n + 1) (by omega)
              (fun _u r => benesRecursiveRoute p c subroute y r) y
              ⟨2 * n, by omega⟩) = p y at hy
        exact hy
      have hs_last : s = ⟨2 * n, by omega⟩ := Fin.ext hslast
      rw [hs_last] at hvertex hbranch
      have hlastbranch :
          benesRecursiveRoute p c subroute x ⟨2 * n, by omega⟩ =
            benesRecursiveRoute p c subroute y ⟨2 * n, by omega⟩ := by
        have hn0 : n ≠ 0 := Nat.ne_of_gt hN
        simpa [benesRecursiveRoute, hn0] using hbranch
      have hvertex_last :
          benesStagePrefix (n := n + 1) (by omega)
              (fun _u r => benesRecursiveRoute p c subroute x r) x
              ⟨2 * n, by omega⟩ =
            benesStagePrefix (n := n + 1) (by omega)
              (fun _u r => benesRecursiveRoute p c subroute y r) y
              ⟨2 * n, by omega⟩ := by
        simpa [benesStagePrefix] using hvertex
      have hpy : p x = p y := by
        calc
          p x = benesStageStep (n := n + 1) (by omega) ⟨2 * n, by omega⟩
              (benesRecursiveRoute p c subroute x ⟨2 * n, by omega⟩)
              (benesStagePrefix (n := n + 1) (by omega)
                (fun _u r => benesRecursiveRoute p c subroute x r) x
                ⟨2 * n, by omega⟩) := hstepx.symm
          _ = benesStageStep (n := n + 1) (by omega) ⟨2 * n, by omega⟩
              (benesRecursiveRoute p c subroute y ⟨2 * n, by omega⟩)
              (benesStagePrefix (n := n + 1) (by omega)
                (fun _u r => benesRecursiveRoute p c subroute y r) y
                ⟨2 * n, by omega⟩) := by rw [hlastbranch, hvertex_last]
          _ = p y := hstepy
      have hxy : x = y := p.injective hpy
      subst y
      rfl
    · let j : Fin (2 * n - 1) := ⟨s.1 - 1, by omega⟩
      have hs : s = ⟨j.1 + 1, by omega⟩ := by
        have hspos : 0 < s.1 := Nat.pos_of_ne_zero hs0
        apply Fin.ext
        simp [j]
        omega
      rw [hs] at hvertex hbranch
      have hpx := benesRecursiveRoute_prefix_internal hN p c subroute x j
      have hpy := benesRecursiveRoute_prefix_internal hN p c subroute y j
      have hpx' :
          benesStagePrefix (n := n + 1) (by omega)
              (fun u r => benesRecursiveRoute p c subroute u r) x
              ⟨j.1 + 1, by omega⟩ =
            Fin.cons (c x)
              (benesStageWalk hN j.1 (by omega)
                (fun i => subroute (c x) (Fin.tail x) ⟨i.1, by omega⟩) (Fin.tail x)) := by
        simpa [benesStagePrefix] using hpx
      have hpy' :
          benesStagePrefix (n := n + 1) (by omega)
              (fun u r => benesRecursiveRoute p c subroute u r) y
              ⟨j.1 + 1, by omega⟩ =
            Fin.cons (c y)
              (benesStageWalk hN j.1 (by omega)
                (fun i => subroute (c y) (Fin.tail y) ⟨i.1, by omega⟩) (Fin.tail y)) := by
        simpa [benesStagePrefix] using hpy
      rw [hpx', hpy'] at hvertex
      have hcolor : c x = c y := congrArg (fun w : Fin (n + 1) → Bool => w 0) hvertex
      rw [← hcolor] at hvertex
      have hsmall :
          benesStageWalk hN j.1 (by omega)
                (fun i => subroute (c x) (Fin.tail x) ⟨i.1, by omega⟩) (Fin.tail x) =
            benesStageWalk hN j.1 (by omega)
              (fun i => subroute (c x) (Fin.tail y) ⟨i.1, by omega⟩) (Fin.tail y) := by
        have ht := congrArg
          (fun w : Fin (n + 1) → Bool => Fin.tail w) hvertex
        simpa using ht
      have hbranch' : subroute (c x) (Fin.tail x) j =
          subroute (c x) (Fin.tail y) j := by
        have hnonzero : ¬ j.1 + 1 = 0 := by omega
        have hnotlast : ¬ j.1 + 1 = 2 * n := by omega
        simpa [benesRecursiveRoute, hnonzero, hnotlast, hcolor.symm] using hbranch
      have hsubedge :
          benesRouteEdge hN (fun u r => subroute (c x) u r) (Fin.tail x) j =
            benesRouteEdge hN (fun u r => subroute (c x) u r) (Fin.tail y) j := by
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · simpa only [benesRouteEdge, benesStagePrefix] using hsmall
        · exact hbranch'
      have hpair : (Fin.tail x, j) = (Fin.tail y, j) := by
        apply hsub_inj (c x)
        exact hsubedge
      have htail : Fin.tail x = Fin.tail y := congrArg Prod.fst hpair
      have hfiber :
          (⟨x, rfl⟩ : {w : Fin (n + 1) → Bool // c w = c x}) =
            ⟨y, hcolor.symm⟩ := by
        apply (benesHeadFiberEquiv c (c x) hc).injective
        simpa [benesHeadFiberEquiv] using htail
      have hxy : x = y := congrArg Subtype.val hfiber
      subst y
      rfl

/-- The case `n = 1` of `exists_benes_edgeDisjointRouteTable`: a single stage that sets the only
bit to that of `p x`. -/
theorem exists_benes_edgeDisjointRouteTable_one
    (p : (Fin 1 → Bool) ≃ (Fin 1 → Bool)) :
    ∃ route : (Fin 1 → Bool) → (Fin (2 * 1 - 1) → Bool),
      (∀ x, benesStageWalk (n := 1) (by omega) (2 * 1 - 1) (by omega)
        (route x) x = p x) ∧
      Function.Injective (fun z : (Fin 1 → Bool) × Fin (2 * 1 - 1) =>
        benesRouteEdge (n := 1) (by omega) route z.1 z.2) := by
  let route : (Fin 1 → Bool) → (Fin (2 * 1 - 1) → Bool) := fun x _ =>
    benesToggleBranch (x 0) (p x 0)
  refine ⟨route, ?_, ?_⟩
  · intro x
    funext q
    have hq : q = 0 := Fin.eq_zero q
    subst q
    simp [route, benesStageWalk, benesStageStep, benesStageCoordinate,
      benesToggleBranch]
    by_cases h : x 0 = (p x) 0
    · simp [h]
    · cases hx : x 0 <;> cases hp : (p x) 0 <;> simp_all
  · intro z z' h
    have hstage : z.2 = z'.2 := by
      exact congrArg (fun e : ((Fin 1 × (Fin 1 → Bool)) × Bool) => e.1.1) h
    have hz : z.2 = 0 := Fin.eq_zero z.2
    have hz' : z'.2 = 0 := Fin.eq_zero z'.2
    have hvertex : z.1 = z'.1 := by
      have hv := congrArg
        (fun e : ((Fin 1 × (Fin 1 → Bool)) × Bool) => e.1.2) h
      simp only [benesRouteEdge] at hv
      rw [hz, hz'] at hv
      simpa [benesRouteEdge, benesStagePrefix, benesStageWalk] using hv
    exact Prod.ext hvertex hstage

/-- **Beneš routing.** For every permutation `p` of `n`-bit words, `n ≥ 1`, there is a route table
whose route from `x` ends at `p x` and whose routes are edge-disjoint: the map sending a word and
a stage to the edge its route uses at that stage is injective.  The proof is the directed Beneš
recursion: `exists_benes_word_coloring_with_target` supplies the first and last switch settings,
and `benesWordInducedFiberPermutation` supplies the permutation for each half-size subnetwork. -/
theorem exists_benes_edgeDisjointRouteTable {n : ℕ} (hN : 0 < n)
    (p : (Fin n → Bool) ≃ (Fin n → Bool)) :
    ∃ route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool),
      (∀ x, benesStageWalk hN (2 * n - 1) (by omega) (route x) x = p x) ∧
      Function.Injective (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
        benesRouteEdge hN route z.1 z.2) := by
  revert hN p
  induction n with
  | zero =>
      intro hN
      omega
  | succ n ih =>
      intro hN p
      by_cases hn : n = 0
      · subst n
        exact exists_benes_edgeDisjointRouteTable_one p
      · have htail : 0 < n := Nat.pos_of_ne_zero hn
        rcases exists_benes_word_coloring_with_target p with ⟨c, d, hc, hd, hp⟩
        let q : Bool → (Fin n → Bool) ≃ (Fin n → Bool) := fun b =>
          benesWordInducedFiberPermutation p c d hp hc hd b
        let subroute : Bool → (Fin n → Bool) → (Fin (2 * n - 1) → Bool) :=
          fun b => Classical.choose (ih htail (q b))
        have hsub : ∀ b y,
            benesStageWalk htail (2 * n - 1) (by omega) (subroute b y) y = q b y := by
          intro b y
          dsimp [subroute]
          exact (Classical.choose_spec (ih htail (q b))).1 y
        let route : (Fin (n + 1) → Bool) →
            (Fin (2 * (n + 1) - 1) → Bool) := fun x s =>
          benesRecursiveRoute p c subroute x s
        have hend := benesRecursiveRoute_endpoint htail p c d hp hc hd subroute hsub
        refine ⟨route, ?_, ?_⟩
        · intro x
          exact hend x
        · have hsub_inj : ∀ b, Function.Injective (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
              benesRouteEdge htail (fun y s => subroute b y s) z.1 z.2) := by
            intro b
            dsimp [subroute]
            exact (Classical.choose_spec (ih htail (q b))).2
          have hedge := benesRecursiveRoute_edge_injective htail p c d hp hc hd
            subroute hsub hsub_inj
          simpa [route] using hedge

end
end PCP.BGHSV04
