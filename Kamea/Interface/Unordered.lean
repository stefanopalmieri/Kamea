import Kamea.Interface.Forced

/-! # Reading without order
The same question when groups have no first and second. A group of two is a tree node
taken up to swapping its sides (`Eqv`); `respects` shows no rule can see the sides.
There is no "take the left side". A group is opened by content: `find k a` looks in the
group `a` for the member in which the quale `k` stands, and gives what stands beside it. -/
namespace Kamea.SelfDescription.Unordered
open Built
variable {X : Type} [DecidableEq X]

/-- The same thing up to swapping the sides of any group in it. -/
inductive Eqv : Built X → Built X → Prop
  | quale q : Eqv (quale q) (quale q)
  | keep {a b a' b'} : Eqv a a' → Eqv b b' → Eqv (two a b) (two a' b')
  | swap {a b a' b'} : Eqv a b' → Eqv b a' → Eqv (two a b) (two a' b')

/-- What stands beside the quale `k` in a group. -/
def beside (k : Built X) : Built X → Option (Built X)
  | quale _ => none
  | two a b => if sameQuale a k then some b else if sameQuale b k then some a else none
/-- The one member in which `k` stands, opened at `k`. Nothing if there are two or none. -/
def find (k : Built X) : Built X → Option (Built X)
  | quale _ => none
  | two g h => match beside k g, beside k h with
    | some y, none => some y
    | none, some y => some y
    | _, _ => none

inductive Rule (X : Type)
  | whole : Rule X
  | keep : Built X → Rule X
  | unite : Rule X → Rule X → Rule X
  | find : Rule X → Rule X → Rule X
  | same : Rule X → Rule X → Rule X → Rule X → Rule X
  | again : Rule X → Rule X

def run (p : Rule X) : Nat → Rule X → Built X → Option (Built X)
  | 0, _, _ => none
  | _+1, .whole, x => some x
  | _+1, .keep t, _ => some t
  | n+1, .unite a b, x => (run p n a x).bind fun u => (run p n b x).bind fun v => some (two u v)
  | n+1, .find k a, x => (run p n k x).bind fun u => (run p n a x).bind fun v => find u v
  | n+1, .same a b c d, x => (run p n a x).bind fun u => (run p n b x).bind fun v =>
      if sameQuale u v then run p n c x else run p n d x
  | n+1, .again a, x => (run p n a x).bind fun v => run p n p v

def Runs (p e : Rule X) (x v : Built X) : Prop := ∃ n, run p n e x = some v
def System (p : Rule X) (x v : Built X) : Prop := Runs p p x v

/-! ## No rule can see an order -/
inductive OEqv : Option (Built X) → Option (Built X) → Prop
  | none : OEqv none none
  | some {a b} : Eqv a b → OEqv (some a) (some b)

omit [DecidableEq X] in
theorem Eqv.rfl' : ∀ x : Built X, Eqv x x
  | .quale q => .quale q | .two a b => .keep (.rfl' a) (.rfl' b)
theorem Eqv.sq {a b c d : Built X} (h : Eqv a b) (h' : Eqv c d) :
    sameQuale a c = sameQuale b d := by cases h <;> cases h' <;> rfl
theorem sq_eq {a b : Built X} (h : sameQuale a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [sameQuale]

theorem beside_eqv {k k' g g' : Built X} (hk : Eqv k k') (h : Eqv g g') :
    OEqv (beside k g) (beside k' g') := by
  cases h with
  | quale => exact .none
  | keep h1 h2 =>
    simp only [beside, h1.sq hk, h2.sq hk]
    split
    · exact .some h2
    · split
      · exact .some h1
      · exact .none
  | @swap a b a' b' h1 h2 =>
    simp only [beside, h1.sq hk, h2.sq hk]
    by_cases p : sameQuale b' k' = true <;> by_cases q : sameQuale a' k' = true <;>
      simp only [p, q, if_true, if_false, Bool.false_eq_true]
    · have e : a' = b' := (sq_eq q).trans (sq_eq p).symm
      subst e; exact .some h2
    · exact .some h2
    · exact .some h1
    · exact .none

theorem find_eqv {k k' g g' : Built X} (hk : Eqv k k') (h : Eqv g g') :
    OEqv (find k g) (find k' g') := by
  cases h with
  | quale => exact .none
  | keep h1 h2 =>
    have a := beside_eqv hk h1; have b := beside_eqv hk h2
    simp only [find]
    generalize beside k _ = o1 at *; generalize beside k _ = o2 at *
    generalize beside k' _ = o3 at *; generalize beside k' _ = o4 at *
    cases a <;> cases b <;> first | exact .none | (apply OEqv.some; assumption)
  | swap h1 h2 =>
    have a := beside_eqv hk h1; have b := beside_eqv hk h2
    simp only [find]
    generalize beside k _ = o1 at *; generalize beside k _ = o2 at *
    generalize beside k' _ = o3 at *; generalize beside k' _ = o4 at *
    cases a <;> cases b <;> first | exact .none | (apply OEqv.some; assumption)

/-- Swap sides anywhere in what shows: the result is the same, up to such swaps. -/
theorem respects (p : Rule X) : ∀ n e x y, Eqv x y → OEqv (run p n e x) (run p n e y) := by
  intro n
  induction n with
  | zero => intros; exact .none
  | succ n ih =>
    intro e x y h
    cases e with
    | whole => exact .some h
    | keep t => exact .some (.rfl' t)
    | unite a b =>
      have h1 := ih a x y h; have h2 := ih b x y h
      simp only [run]
      generalize run p n a x = o1 at *; generalize run p n a y = o2 at *
      generalize run p n b x = o3 at *; generalize run p n b y = o4 at *
      cases h1 with
      | none => exact .none
      | some h1 => cases h2 with
        | none => exact .none
        | some h2 => exact .some (.keep h1 h2)
    | find a b =>
      have h1 := ih a x y h; have h2 := ih b x y h
      simp only [run]
      generalize run p n a x = o1 at *; generalize run p n a y = o2 at *
      generalize run p n b x = o3 at *; generalize run p n b y = o4 at *
      cases h1 with
      | none => exact .none
      | some h1 => cases h2 with
        | none => exact .none
        | some h2 => exact find_eqv h1 h2
    | same a b c d =>
      have h1 := ih a x y h; have h2 := ih b x y h
      have h3 := ih c x y h; have h4 := ih d x y h
      simp only [run]
      generalize run p n a x = o1 at *; generalize run p n a y = o2 at *
      generalize run p n b x = o3 at *; generalize run p n b y = o4 at *
      cases h1 with
      | none => exact .none
      | some h1 => cases h2 with
        | none => exact .none
        | some h2 =>
          simp only [Option.bind_some, h1.sq h2]
          split
          · exact h3
          · exact h4
    | again a =>
      have h1 := ih a x y h
      simp only [run]
      generalize run p n a x = o1 at *; generalize run p n a y = o2 at *
      cases h1 with
      | none => exact .none
      | some h1 => exact ih p _ _ h1

/-! ## Running, step by step -/
theorem mono (p : Rule X) : ∀ n m e x v, n ≤ m → run p n e x = some v → run p m e x = some v := by
  intro n
  induction n with
  | zero => intro m e x v _ h; simp [run] at h
  | succ n ih =>
    intro m e x v hm h
    obtain ⟨m, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    have hm : n ≤ m := by omega
    cases e with
    | whole => simpa [run] using h
    | keep t => simpa [run] using h
    | unite a b =>
      simp only [run, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨u, hu, w, hw, e⟩ := h
      exact ⟨u, ih _ _ _ _ hm hu, w, ih _ _ _ _ hm hw, e⟩
    | find a b =>
      simp only [run, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨u, hu, w, hw, e⟩ := h
      exact ⟨u, ih _ _ _ _ hm hu, w, ih _ _ _ _ hm hw, e⟩
    | same a b c d =>
      simp only [run, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨u, hu, w, hw, e⟩ := h
      refine ⟨u, ih _ _ _ _ hm hu, w, ih _ _ _ _ hm hw, ?_⟩
      split at e <;> rename_i q <;> simp only [q, if_true, if_false, Bool.false_eq_true] <;>
        exact ih _ _ _ _ hm e
    | again a =>
      simp only [run, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨u, hu, e⟩ := h; exact ⟨u, ih _ _ _ _ hm hu, ih _ _ _ _ hm e⟩

theorem one_result {p e : Rule X} {x v w : Built X} (h : Runs p e x v) (h' : Runs p e x w) : v = w := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'
  have a := mono p n (max n m) e x v (le_max_left ..) h
  have b := mono p m (max n m) e x w (le_max_right ..) h'
  exact Option.some.inj (a.symm.trans b)

section steps
variable {p a b c d : Rule X} {x u v w : Built X}
theorem r_whole : Runs p .whole x x := ⟨1, rfl⟩
theorem r_keep {t} : Runs p (.keep t) x t := ⟨1, rfl⟩
theorem r_unite (h : Runs p a x u) (h' : Runs p b x v) : Runs p (.unite a b) x (two u v) := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'
  exact ⟨max n m + 1, by simp [run, mono p n _ a x u (le_max_left n m) h, mono p m _ b x v (le_max_right n m) h']⟩
theorem r_find (h : Runs p a x u) (h' : Runs p b x v) (k : find u v = some w) :
    Runs p (.find a b) x w := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'
  exact ⟨max n m + 1, by simp [run, mono p n _ a x u (le_max_left n m) h, mono p m _ b x v (le_max_right n m) h', k]⟩
theorem r_same (h : Runs p a x u) (h' : Runs p b x v)
    (k : Runs p (if sameQuale u v then c else d) x w) : Runs p (.same a b c d) x w := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'; obtain ⟨l, k⟩ := k
  have h1 := mono p n (n+m+l) a x u (by omega) h
  have h2 := mono p m (n+m+l) b x v (by omega) h'
  have h3 := mono p l (n+m+l) _ x w (by omega) k
  refine ⟨n+m+l+1, ?_⟩
  simp only [run, h1, h2, Option.bind_some]
  split <;> rename_i q <;> simpa [q] using h3
theorem r_again (h : Runs p a x u) (h' : Runs p p u v) : Runs p (.again a) x v := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'
  exact ⟨max n m + 1, by simp [run, mono p n _ a x u (le_max_left n m) h, mono p m _ p u v (le_max_right n m) h']⟩
end steps

/-! ## Two roles from two different marks -/
def box (t : Built X) : Built X := two (two (mark .whole) t) (two (mark .keep) (mark .keep))
/-- `a` in one role, `b` in the other. The roles are told by their marks, not by a side. -/
def pr (a b : Built X) : Built X := two (two (mark .left) (box a)) (two (mark .right) (box b))
def fst (a : Rule X) : Rule X := .find (.keep (mark .whole)) (.find (.keep (mark .left)) a)
def snd (a : Rule X) : Rule X := .find (.keep (mark .whole)) (.find (.keep (mark .right)) a)
def boxR (a : Rule X) : Rule X :=
  .unite (.unite (.keep (mark .whole)) a) (.keep (two (mark .keep) (mark .keep)))
def prR (a b : Rule X) : Rule X :=
  .unite (.unite (.keep (mark .left)) (boxR a)) (.unite (.keep (mark .right)) (boxR b))

theorem f_box (a : Built X) : find (mark .whole) (box a) = some a := by
  simp [find, box, beside, mark, sameQuale]
theorem f_left (a b : Built X) : find (mark .left) (pr a b) = some (box a) := by
  simp [find, pr, box, beside, mark, sameQuale]
theorem f_right (a b : Built X) : find (mark .right) (pr a b) = some (box b) := by
  simp [find, pr, box, beside, mark, sameQuale]

section
variable {p a b : Rule X} {x u v : Built X} {n : Nat}
theorem r_fst (h : Runs p a x (pr u v)) : Runs p (fst a) x u :=
  r_find r_keep (r_find r_keep h (f_left ..)) (f_box _)
theorem r_snd (h : Runs p a x (pr u v)) : Runs p (snd a) x v :=
  r_find r_keep (r_find r_keep h (f_right ..)) (f_box _)
theorem r_box (h : Runs p a x u) : Runs p (boxR a) x (box u) := r_unite (r_unite r_keep h) r_keep
theorem r_pr (h : Runs p a x u) (h' : Runs p b x v) : Runs p (prR a b) x (pr u v) :=
  r_unite (r_unite r_keep (r_box h)) (r_unite r_keep (r_box h'))
theorem i_unite {v} (h : run p n (.unite a b) x = some v) :
    ∃ j < n, ∃ u w, run p j a x = some u ∧ run p j b x = some w := by
  cases n with
  | zero => simp [run] at h
  | succ n =>
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, w, hw, -⟩ := h; exact ⟨n, by omega, u, w, hu, hw⟩
theorem i_pr {v} (h : run p n (prR a b) x = some v) : ∃ j < n, ∃ w, run p j b x = some w := by
  obtain ⟨j1, l1, _, _, -, h⟩ := i_unite h
  obtain ⟨j2, l2, _, _, -, h⟩ := i_unite h
  obtain ⟨j3, l3, _, _, h, -⟩ := i_unite h
  obtain ⟨j4, l4, _, w, -, h⟩ := i_unite h
  exact ⟨j4, by omega, w, h⟩
end

/-! ## The reader -/
def describe : Rule X → Built X
  | .whole => pr (mark .whole) (mark .whole)
  | .keep t => pr (mark .keep) t
  | .unite a b => pr (mark .unite) (pr (describe a) (describe b))
  | .find a b => pr (mark .left) (pr (describe a) (describe b))
  | .same a b c d => pr (mark .same) (pr (pr (describe a) (describe b)) (pr (describe c) (describe d)))
  | .again a => pr (mark .again) (describe a)
def shown (d e x : Built X) : Built X := pr (pr d e) x
/-- How a system is written down: its description, and the part to start from. -/
def write (p : Rule X) : Built X := pr (describe p) (describe p)

def D : Rule X := fst (fst .whole)
def M : Rule X := fst (snd (fst .whole))
def Arg : Rule X := snd (snd (fst .whole))
def S : Rule X := snd .whole
def rd (a : Rule X) : Rule X := .again (prR (prR D a) S)
def pick (m : Mark) (c d : Rule X) : Rule X := .same M (.keep (mark m)) c d
def reader : Rule X :=
  pick .whole S <|
  pick .keep Arg <|
  pick .unite (.unite (rd (fst Arg)) (rd (snd Arg))) <|
  pick .left (.find (rd (fst Arg)) (rd (snd Arg))) <|
  pick .same (.same (rd (fst (fst Arg))) (rd (snd (fst Arg)))
                    (rd (fst (snd Arg))) (rd (snd (snd Arg)))) <|
  .again (prR (prR D D) (rd Arg))

section
variable {p a c e : Rule X} {d x g u v : Built X} {s m : Mark} {n : Nat}
theorem r_S : Runs p S (shown d g x) x := r_snd r_whole
theorem r_D : Runs p D (shown d g x) d := r_fst (r_fst r_whole)
theorem r_Arg : Runs p Arg (shown d (pr u v) x) v := r_snd (r_snd (r_fst r_whole))
theorem r_M : Runs p M (shown d (pr u v) x) u := r_fst (r_snd (r_fst r_whole))
theorem r_pick (k : Runs p (if s = m then c else e) (shown d (pr (mark s) g) x) v) :
    Runs p (pick m c e) (shown d (pr (mark s) g) x) v := by
  refine r_same r_M r_keep ?_
  by_cases h : s = m <;> simpa [sameQuale, mark, h] using k
theorem r_rd (h : Runs p a (shown d g x) u) (k : Runs p p (shown d u x) v) :
    Runs p (rd a) (shown d g x) v := r_again (r_pr (r_pr r_D h) r_S) k
theorem i_pick (h : run p n (pick m c e) (shown d (pr (mark s) g) x) = some v) :
    ∃ k < n, run p k (if s = m then c else e) (shown d (pr (mark s) g) x) = some v := by
  cases n with
  | zero => simp [run] at h
  | succ n =>
    simp only [pick, run, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, w, hw, e⟩ := h
    have hu := one_result ⟨n, hu⟩ r_M
    have hw := one_result ⟨n, hw⟩ r_keep
    subst hu hw
    refine ⟨n, by omega, ?_⟩
    by_cases q : s = m <;> simpa [sameQuale, mark, q] using e
theorem i_rd (ha : Runs p a (shown d g x) u) (h : run p n (rd a) (shown d g x) = some v) :
    ∃ k < n, run p k p (shown d u x) = some v := by
  cases n with
  | zero => simp [run] at h
  | succ n =>
    simp only [rd, run, Option.bind_eq_some_iff] at h
    obtain ⟨w, hw, e⟩ := h
    have := one_result ⟨n, hw⟩ (r_pr (r_pr r_D ha) r_S)
    subst this; exact ⟨n, by omega, e⟩
end

theorem complete (p : Rule X) (n : Nat) : ∀ e x v, run p n e x = some v →
    Runs reader reader (shown (describe p) (describe e) x) v := by
  induction n with
  | zero => intro e x v h; simp [run] at h
  | succ n ih =>
    intro e x v h
    cases e with
    | whole => simp only [run, Option.some.injEq] at h; subst h; exact r_pick (by simpa using r_S)
    | keep t =>
      simp only [run, Option.some.injEq] at h; subst h
      exact r_pick (by simpa using r_pick (by simpa using r_Arg))
    | unite a b =>
      simp only [run, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, w, hw, rfl⟩ := h
      iterate 2 (refine r_pick ?_; simp only [reduceCtorEq, if_false])
      refine r_pick ?_; simp only [if_true]
      exact r_unite (r_rd (r_fst r_Arg) (ih _ _ _ hu)) (r_rd (r_snd r_Arg) (ih _ _ _ hw))
    | find a b =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, e⟩ := h
      iterate 3 (refine r_pick ?_; simp only [reduceCtorEq, if_false])
      refine r_pick ?_; simp only [if_true]
      exact r_find (r_rd (r_fst r_Arg) (ih _ _ _ hu)) (r_rd (r_snd r_Arg) (ih _ _ _ hw)) e
    | same a b c d =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, e⟩ := h
      iterate 4 (refine r_pick ?_; simp only [reduceCtorEq, if_false])
      refine r_pick ?_; simp only [if_true]
      refine r_same (r_rd (r_fst (r_fst r_Arg)) (ih _ _ _ hu))
        (r_rd (r_snd (r_fst r_Arg)) (ih _ _ _ hw)) ?_
      split at e <;> rename_i q <;> simp only [q, if_true, if_false, Bool.false_eq_true]
      · exact r_rd (r_fst (r_snd r_Arg)) (ih _ _ _ e)
      · exact r_rd (r_snd (r_snd r_Arg)) (ih _ _ _ e)
    | again a =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      iterate 5 (refine r_pick ?_; simp only [reduceCtorEq, if_false])
      exact r_again (r_pr (r_pr r_D r_D) (r_rd r_Arg (ih _ _ _ hu))) (ih _ _ _ e)

theorem sound (p : Rule X) (n : Nat) : ∀ e x v,
    run reader n reader (shown (describe p) (describe e) x) = some v → Runs p e x v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro e x v h
    cases e with
    | whole =>
      obtain ⟨k, -, h⟩ := i_pick h
      exact one_result ⟨k, by simpa using h⟩ r_S ▸ r_whole
    | keep t =>
      obtain ⟨k, -, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k, -, h⟩ := i_pick h
      exact one_result ⟨k, by simpa using h⟩ r_Arg ▸ r_keep
    | unite a b =>
      obtain ⟨k1, l1, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k2, l2, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k3, l3, h⟩ := i_pick h; simp only [if_true] at h
      cases k3 with
      | zero => simp [run] at h
      | succ k =>
        simp only [run, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨u, hu, w, hw, rfl⟩ := h
        obtain ⟨i, li, hu⟩ := i_rd (r_fst r_Arg) hu
        obtain ⟨j, lj, hw⟩ := i_rd (r_snd r_Arg) hw
        exact r_unite (ih i (by omega) _ _ _ hu) (ih j (by omega) _ _ _ hw)
    | find a b =>
      obtain ⟨k1, l1, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k2, l2, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k3, l3, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k4, l4, h⟩ := i_pick h; simp only [if_true] at h
      cases k4 with
      | zero => simp [run] at h
      | succ k =>
        simp only [run, Option.bind_eq_some_iff] at h
        obtain ⟨u, hu, w, hw, e⟩ := h
        obtain ⟨i, li, hu⟩ := i_rd (r_fst r_Arg) hu
        obtain ⟨j, lj, hw⟩ := i_rd (r_snd r_Arg) hw
        exact r_find (ih i (by omega) _ _ _ hu) (ih j (by omega) _ _ _ hw) e
    | same a b c d =>
      obtain ⟨k1, l1, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k2, l2, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k3, l3, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k4, l4, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k5, l5, h⟩ := i_pick h; simp only [if_true] at h
      cases k5 with
      | zero => simp [run] at h
      | succ k =>
        simp only [run, Option.bind_eq_some_iff] at h
        obtain ⟨u, hu, w, hw, e⟩ := h
        obtain ⟨i, li, hu⟩ := i_rd (r_fst (r_fst r_Arg)) hu
        obtain ⟨j, lj, hw⟩ := i_rd (r_snd (r_fst r_Arg)) hw
        refine r_same (ih i (by omega) _ _ _ hu) (ih j (by omega) _ _ _ hw) ?_
        split at e <;> rename_i q <;> simp only [q, if_true, if_false, Bool.false_eq_true]
        · obtain ⟨l, ll, e⟩ := i_rd (r_fst (r_snd r_Arg)) e
          exact ih l (by omega) _ _ _ e
        · obtain ⟨l, ll, e⟩ := i_rd (r_snd (r_snd r_Arg)) e
          exact ih l (by omega) _ _ _ e
    | again a =>
      obtain ⟨k1, l1, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k2, l2, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k3, l3, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k4, l4, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k5, l5, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      cases k5 with
      | zero => simp [run] at h
      | succ k =>
        rw [run] at h
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨w, hw, e⟩ := h
        obtain ⟨j', lj', y, h3⟩ := i_pr hw
        obtain ⟨i, li, h4⟩ := i_rd r_Arg h3
        have r := ih i (by omega) _ _ _ h4
        cases one_result ⟨k, hw⟩ (r_pr (r_pr r_D r_D) ⟨j', h3⟩)
        exact r_again r (ih k (by omega) _ _ _ e)

/-- What a description stands for, as read by the reader. -/
def StandsFor (d : Built X) (x v : Built X) : Prop := System reader (pr d x) v
theorem read_back (p : Rule X) (x v : Built X) : StandsFor (write p) x v ↔ System p x v :=
  ⟨fun ⟨n, h⟩ => sound p n p x v h, fun ⟨n, h⟩ => complete p n p x v h⟩
/-- With no order anywhere, the reader still reads itself. -/
theorem reads_itself (x v : Built X) : StandsFor (write reader) x v ↔ System reader x v :=
  read_back reader x v
/-- Rearranging a description changes nothing that comes of reading it. -/
theorem rearranged {d d' x x' v : Built X} (h : Eqv d d') (hx : Eqv x x') (hr : StandsFor d x v) :
    ∃ w, Eqv v w ∧ StandsFor d' x' w := by
  obtain ⟨n, hn⟩ := hr
  have b : ∀ {t t' : Built X}, Eqv t t' → Eqv (box t) (box t') := fun h =>
    .keep (.keep (.rfl' _) h) (.rfl' _)
  have q : ∀ {t t' s s' : Built X}, Eqv t t' → Eqv s s' → Eqv (pr t s) (pr t' s') := fun h h' =>
    .keep (.keep (.rfl' _) (b h)) (.keep (.rfl' _) (b h'))
  have := respects reader n reader _ _ (q h hx)
  rw [hn] at this
  generalize e : run reader n reader (pr d' x') = o at this
  cases this with | some r => exact ⟨_, r, n, e⟩

/-! ## What a reader cannot do without -/
def uses (m : Mark) : Rule X → Bool
  | .whole => m = .whole
  | .keep _ => m = .keep
  | .unite a b => m = .unite || uses m a || uses m b
  | .find a b => m = .left || uses m a || uses m b
  | .same a b c d => m = .same || uses m a || uses m b || uses m c || uses m d
  | .again a => m = .again || uses m a

/-- Shown a bare group of a description and a thing, NO system reads, whatever the way of
writing: nothing says which of the two is the description. -/
theorem bare_group_unreadable (E : Rule X) (δ : Rule X → Built X) :
    ¬ ∀ p x v, System p x v → ∃ w, Eqv v w ∧ System E (two (δ p) x) w := by
  intro h
  let a : Rule X := .keep (mark .left); let b : Rule X := .keep (mark .right)
  obtain ⟨v, hv, n, hn⟩ := h a (δ b) _ r_keep
  obtain ⟨w, hw, hr⟩ := h b (δ a) _ r_keep
  have := respects E n E _ _ (.swap (.rfl' (δ a)) (.rfl' (δ b)) : Eqv (two (δ a) (δ b)) (two (δ b) (δ a)))
  rw [hn] at this
  generalize e : run E n E (two (δ b) (δ a)) = o at this
  cases this with
  | some r =>
    cases one_result ⟨n, e⟩ hr
    cases hv; cases hw; cases r

def isGroup : Built X → Bool | quale _ => false | two _ _ => true

/-- Knowing no quale, a system shown a group never gets a quale out of it. -/
theorem nothing_known {p : Rule X} (hp : uses .keep p = false) : ∀ n e x v,
    uses .keep e = false → isGroup x = true → run p n e x = some v → isGroup v = true := by
  intro n
  induction n with
  | zero => intro e x v _ _ h; simp [run] at h
  | succ n ih =>
    intro e x v he gx h
    cases e <;> simp [uses] at he
    · simp only [run, Option.some.injEq] at h; subst h; exact gx
    · simp only [run, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, w, hw, rfl⟩ := h; rfl
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, e⟩ := h
      have g := ih _ _ _ he.1 gx hu
      cases u with
      | quale => simp [isGroup] at g
      | two a b =>
        have none : ∀ t : Built X, beside (two a b) t = none := by
          intro t; cases t with
          | quale => rfl
          | two c d => cases c <;> cases d <;> rfl
        cases w <;> simp [find, none] at e
    · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, e⟩ := h
      split at e
      · exact ih _ _ _ h3 gx e
      · exact ih _ _ _ h4 gx e
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      exact ih _ _ _ hp (ih _ _ _ he gx hu) e

/-- `E`, shown `δ p` and `x` in marked roles, gives what `p` gives on `x` (up to swaps). -/
def Follows (E : Rule X) (δ : Rule X → Built X) : Prop :=
  ∀ p x v, System p x v → ∃ w, Eqv v w ∧ System E (pr (δ p) x) w

/-- **Without order a reader must already know some quale.** (With order it need not:
`NoKeep.reads`.) -/
theorem keep_forced {E : Rule X} {δ} (h : Follows E δ) : uses .keep E = true := by
  by_contra q; simp only [Bool.not_eq_true] at q
  obtain ⟨w, hw, n, hn⟩ := h (.keep (mark .left)) (mark .left) _ r_keep
  have := nothing_known q n E _ _ q rfl hn
  cases hw; simp [isGroup] at this

theorem run_const {p : Rule X} : ∀ n e x y,
    uses .whole e = false → run p n e x = run p n e y := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro e x y he
    cases e <;> simp [uses] at he
    · rfl
    · simp only [run]; rw [ih _ x y he.1, ih _ x y he.2]
    · simp only [run]; rw [ih _ x y he.1, ih _ x y he.2]
    · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he
      simp only [run]; rw [ih _ x y h1, ih _ x y h2, ih _ x y h3, ih _ x y h4]
    · simp only [run]; rw [ih _ x y he]
theorem whole_forced {E : Rule X} {δ} (h : Follows E δ) : uses .whole E = true := by
  by_contra q; simp only [Bool.not_eq_true] at q
  obtain ⟨v, e1, n, h1⟩ := h .whole (mark .left) _ r_whole
  obtain ⟨w, e2, h2⟩ := h .whole (mark .right) _ r_whole
  rw [run_const n E _ (pr (δ .whole) (mark .right)) q] at h1
  cases one_result ⟨n, h1⟩ h2
  cases e1; cases e2

/-- Alike to a system that cannot open: the same quale, or both groups. -/
def Alike (a b : Built X) : Prop := a = b ∨ (isGroup a = true ∧ isGroup b = true)
theorem Alike.sq {a b c d : Built X} (h : Alike a b) (h' : Alike c d) :
    sameQuale a c = sameQuale b d := by
  rcases h with rfl | ⟨h1, h2⟩ <;> rcases h' with rfl | ⟨h3, h4⟩
  · rfl
  · cases c <;> cases d <;> simp_all [isGroup, sameQuale]
  · cases a <;> cases b <;> simp_all [isGroup, sameQuale]
  · cases a <;> cases b <;> simp_all [isGroup, sameQuale]
theorem run_alike {p : Rule X} (hp : uses .left p = false) : ∀ n e x y v,
    uses .left e = false → Alike x y → run p n e x = some v →
    ∃ w, run p n e y = some w ∧ Alike v w := by
  intro n
  induction n with
  | zero => intro e x y v _ _ h; simp [run] at h
  | succ n ih =>
    intro e x y v he hxy h
    cases e <;> simp [uses] at he
    · simp only [run, Option.some.injEq] at h; subst h; exact ⟨y, rfl, hxy⟩
    · simp only [run, Option.some.injEq] at h; subst h; exact ⟨_, rfl, .inl rfl⟩
    · simp only [run, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, w, hw, rfl⟩ := h
      obtain ⟨u', hu', _⟩ := ih _ _ _ _ he.1 hxy hu
      obtain ⟨w', hw', _⟩ := ih _ _ _ _ he.2 hxy hw
      exact ⟨two u' w', by simp [run, hu', hw'], .inr ⟨rfl, rfl⟩⟩
    · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, e⟩ := h
      obtain ⟨u', hu', r⟩ := ih _ _ _ _ h1 hxy hu
      obtain ⟨w', hw', r'⟩ := ih _ _ _ _ h2 hxy hw
      simp only [run, hu', hw', Option.bind_some, ← r.sq r']
      split at e <;> rename_i q <;> simp only [q, if_true, if_false, Bool.false_eq_true]
      · exact ih _ _ _ _ h3 hxy e
      · exact ih _ _ _ _ h4 hxy e
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      obtain ⟨u', hu', r⟩ := ih _ _ _ _ he hxy hu
      simp only [run, hu', Option.bind_some]
      exact ih _ _ _ _ hp r e
theorem find_forced {E : Rule X} {δ} (h : Follows E δ) : uses .left E = true := by
  by_contra q; simp only [Bool.not_eq_true] at q
  obtain ⟨v, e1, n, h1⟩ := h .whole (mark .left) _ r_whole
  obtain ⟨w, e2, h2⟩ := h .whole (mark .right) _ r_whole
  obtain ⟨w', hw, r⟩ := run_alike q n E _ (pr (δ .whole) (mark .right)) _ q (.inr ⟨rfl, rfl⟩) h1
  cases one_result ⟨n, hw⟩ h2
  cases e1; cases e2; rcases r with r | r
  · cases r
  · simp [isGroup] at r

/-! Depth, for `again` and `unite`. -/
def reach : Rule X → Nat
  | .whole => 0
  | .keep t => depth t
  | .unite a b => reach a + reach b + 1
  | .find a b => reach a + reach b
  | .same a b c d => reach a + reach b + reach c + reach d
  | .again a => reach a
omit [DecidableEq X] in
theorem depth_eqv {a b : Built X} (h : Eqv a b) : depth a = depth b := by
  induction h with
  | quale => rfl
  | keep _ _ h1 h2 => simp [depth, h1, h2]
  | swap _ _ h1 h2 => simp [depth, h1, h2, max_comm]
theorem beside_depth {k g v : Built X} (h : beside k g = some v) : depth v < depth g := by
  cases g with
  | quale => simp [beside] at h
  | two a b =>
    simp only [beside] at h; simp only [depth]
    split at h
    · cases h; omega
    · split at h
      · cases h; omega
      · cases h
theorem find_depth {k g v : Built X} (h : find k g = some v) : depth v < depth g := by
  cases g with
  | quale => simp [find] at h
  | two a b =>
    simp only [find] at h; simp only [depth]
    split at h
    · cases h; have := beside_depth (by assumption : beside k a = some v); omega
    · cases h; have := beside_depth (by assumption : beside k b = some v); omega
    · cases h
omit [DecidableEq X] in
theorem depth_pr (a b : Built X) : depth (pr a b) = max (depth a) (depth b) + 4 := by
  simp [pr, box, depth, mark]

theorem depth_bound {p : Rule X} : ∀ n e x v, uses .again e = false →
    run p n e x = some v → depth v ≤ depth x + reach e := by
  intro n
  induction n with
  | zero => intro e x v _ h; simp [run] at h
  | succ n ih =>
    intro e x v he h
    cases e <;> simp [uses] at he
    · simp only [run, Option.some.injEq] at h; subst h; simp [reach]
    · simp only [run, Option.some.injEq] at h; subst h; simp [reach]
    · simp only [run, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, w, hw, rfl⟩ := h
      have := ih _ _ _ he.1 hu; have := ih _ _ _ he.2 hw
      simp only [depth, reach]; omega
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, e⟩ := h
      have := ih _ _ _ he.2 hw; have := find_depth e
      simp only [reach]; omega
    · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, e⟩ := h
      simp only [reach]
      split at e
      · have := ih _ _ _ h3 e; omega
      · have := ih _ _ _ h4 e; omega

def row : Nat → Built X
  | 0 => pr (mark .whole) (mark .whole)
  | n+1 => pr (row n) (mark .again)
def grown : Nat → Built X
  | 0 => mark .whole
  | n+1 => pr (pr (grown n) (mark .whole)) (mark .whole)
def grower : Rule X :=
  .same (snd .whole) (.keep (mark .again))
    (prR (prR (.again (fst .whole)) (.keep (mark .whole))) (.keep (mark .whole)))
    (.keep (mark .whole))
theorem grower_grows : ∀ n, System (grower : Rule X) (row n) (grown n)
  | 0 => r_same (r_snd r_whole) r_keep (by simpa [sameQuale, mark] using r_keep)
  | n+1 => r_same (r_snd r_whole) r_keep (by
      simpa [sameQuale, mark] using
        r_pr (r_pr (r_again (r_fst r_whole) (grower_grows n)) r_keep) r_keep)
omit [DecidableEq X] in
theorem depth_row : ∀ n, depth (row n : Built X) = 4 * n + 4
  | 0 => by simp [row, depth_pr, depth, mark]
  | n+1 => by simp [row, depth_pr, depth_row n, depth, mark]; omega
omit [DecidableEq X] in
theorem depth_grown : ∀ n, depth (grown n : Built X) = 8 * n
  | 0 => rfl
  | n+1 => by simp [grown, depth_pr, depth_grown n, depth, mark]; omega
theorem again_forced {E : Rule X} {δ} (h : Follows E δ) : uses .again E = true := by
  by_contra q; simp only [Bool.not_eq_true] at q
  let N := depth (δ grower) + reach E + 3
  obtain ⟨w, e, n, hn⟩ := h grower (row N) _ (grower_grows N)
  have := depth_bound n E _ _ q hn
  rw [← depth_eqv e, depth_grown, depth_pr, depth_row] at this; omega

theorem no_test_no_end {p : Rule X} : ∀ n e x v, uses .same e = false → uses .again e = true →
    run p n e x = some v → ∃ m < n, ∃ y w, run p m p y = some w := by
  intro n
  induction n with
  | zero => intro e x v _ _ h; simp [run] at h
  | succ n ih =>
    intro e x v he ha h
    have up : (∃ m < n, ∃ y w, run p m p y = some w) → ∃ m < n+1, ∃ y w, run p m p y = some w :=
      fun ⟨m, l, r⟩ => ⟨m, by omega, r⟩
    cases e <;> simp [uses] at he ha
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, -⟩ := h
      rcases ha with ha | ha
      · exact up (ih _ _ _ he.1 ha hu)
      · exact up (ih _ _ _ he.2 ha hw)
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, -⟩ := h
      rcases ha with ha | ha
      · exact up (ih _ _ _ he.1 ha hu)
      · exact up (ih _ _ _ he.2 ha hw)
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, -, h⟩ := h; exact ⟨n, by omega, u, v, h⟩
theorem same_forced {E : Rule X} {δ} (h : Follows E δ) : uses .same E = true := by
  by_contra q; simp only [Bool.not_eq_true] at q
  have none : ∀ n x v, run E n E x ≠ some v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x v hr
      obtain ⟨m, l, y, w, r⟩ := no_test_no_end n E x v q (again_forced h) hr
      exact ih m l y w r
  obtain ⟨w, -, n, hn⟩ := h .whole (mark .left) _ r_whole
  exact none _ _ _ hn

theorem no_unite {p : Rule X} {B : Nat} (hB : reach p ≤ B) (hp : uses .unite p = false) :
    ∀ n e x v, uses .unite e = false → reach e ≤ B → depth x ≤ B →
    run p n e x = some v → depth v ≤ B := by
  intro n
  induction n with
  | zero => intro e x v _ _ _ h; simp [run] at h
  | succ n ih =>
    intro e x v he re gx h
    cases e <;> simp [uses] at he <;> simp only [reach] at re
    · simp only [run, Option.some.injEq] at h; subst h; exact gx
    · simp only [run, Option.some.injEq] at h; subst h; exact re
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, e⟩ := h
      have := ih _ _ _ he.2 (by omega) gx hw; have := find_depth e; omega
    · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, e⟩ := h
      split at e
      · exact ih _ _ _ h3 (by omega) gx e
      · exact ih _ _ _ h4 (by omega) gx e
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      exact ih _ _ _ hp hB (ih _ _ _ he re gx hu) e
theorem unite_forced {E : Rule X} {δ} (h : Follows E δ) : uses .unite E = true := by
  by_contra q; simp only [Bool.not_eq_true] at q
  let p : Rule X := prR (prR .whole .whole) .whole
  let N := depth (δ p) + reach E
  obtain ⟨w, e, n, hn⟩ := h p (row N) _ (r_pr (r_pr r_whole r_whole) r_whole)
  have d := depth_row (X := X) N
  have := no_unite (B := depth (row N : Built X) + 4) (by omega) q n E _ _ q (by omega)
    (by rw [depth_pr]; omega) hn
  rw [← depth_eqv e, depth_pr, depth_pr] at this; omega

/-- Without order, every ability on the list is forced. (`.right` is not on this list:
`find`, tagged `.left`, is the only way to open.) -/
theorem all_forced {E : Rule X} {δ} (h : Follows E δ) : ∀ m : Mark, m ≠ .right → uses m E = true := by
  intro m hm
  cases m
  · exact whole_forced h
  · exact keep_forced h
  · exact unite_forced h
  · exact find_forced h
  · exact absurd rfl hm
  · exact same_forced h
  · exact again_forced h

/-- The forcing is not empty: a reader in this sense exists. -/
theorem reader_exists : ∃ (E : Rule X) (δ : Rule X → Built X), Follows E δ :=
  ⟨reader, write, fun p x v h => ⟨v, .rfl' v, (read_back p x v).2 h⟩⟩

#eval size (describe (reader : Rule Empty))
#print axioms respects
#print axioms read_back
#print axioms reads_itself
#print axioms rearranged
#print axioms bare_group_unreadable
#print axioms all_forced
#print axioms reader_exists
end Kamea.SelfDescription.Unordered
