import Mathlib.Data.Fintype.Basic

/-! # A system that reads its own description
Built things are made from quales by uniting two at a time. A rule is itself
describable as a built thing. One rule, `reader`, reads every description,
its own included, and gives back exactly the system described. -/
namespace Kamea.SelfDescription

/-- Seven quales used as marks in descriptions. -/
inductive Mark | whole | keep | unite | left | right | same | again deriving DecidableEq

variable {X : Type} [DecidableEq X]

/-- Built things over the marks and any further quales `X`. -/
inductive Built (X : Type) | quale : Mark ⊕ X → Built X | two : Built X → Built X → Built X
open Built

/-- Rules: seven ways to go from what shows to a result. -/
inductive Rule (X : Type)
  | whole : Rule X                                  -- what shows, as it is
  | keep : Built X → Rule X                         -- a fixed thing
  | unite : Rule X → Rule X → Rule X
  | left : Rule X → Rule X                          -- open, take one side
  | right : Rule X → Rule X
  | same : Rule X → Rule X → Rule X → Rule X → Rule X  -- same quale? then this, else that
  | again : Rule X → Rule X                         -- use the system's own rule on the result

def sameQuale : Built X → Built X → Bool
  | quale a, quale b => a = b
  | _, _ => false

/-- `run p n e x`: what `e` gives on `x` in the system whose rule is `p`, within `n` steps down. -/
def run (p : Rule X) : Nat → Rule X → Built X → Option (Built X)
  | 0, _, _ => none
  | _+1, .whole, x => some x
  | _+1, .keep t, _ => some t
  | n+1, .unite a b, x => (run p n a x).bind fun u => (run p n b x).bind fun v => some (two u v)
  | n+1, .left a, x => (run p n a x).bind fun | two u _ => some u | _ => none
  | n+1, .right a, x => (run p n a x).bind fun | two _ v => some v | _ => none
  | n+1, .same a b c d, x => (run p n a x).bind fun u => (run p n b x).bind fun v =>
      if sameQuale u v then run p n c x else run p n d x
  | n+1, .again a, x => (run p n a x).bind fun v => run p n p v

def Runs (p e : Rule X) (x v : Built X) : Prop := ∃ n, run p n e x = some v
/-- The system whose rule is `p`: what shows, and what comes of it. -/
def System (p : Rule X) (x v : Built X) : Prop := Runs p p x v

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
    | left a =>
      simp only [run, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨u, hu, e⟩ := h; exact ⟨u, ih _ _ _ _ hm hu, e⟩
    | right a =>
      simp only [run, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨u, hu, e⟩ := h; exact ⟨u, ih _ _ _ _ hm hu, e⟩
    | same a b c d =>
      simp only [run, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨u, hu, w, hw, e⟩ := h
      refine ⟨u, ih _ _ _ _ hm hu, w, ih _ _ _ _ hm hw, ?_⟩
      split at e <;> rename_i q <;> simp only [q, if_true, if_false, Bool.false_eq_true] <;>
        exact ih _ _ _ _ hm e
    | again a =>
      simp only [run, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨u, hu, e⟩ := h; exact ⟨u, ih _ _ _ _ hm hu, ih _ _ _ _ hm e⟩

/-- A system gives at most one result. -/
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
theorem r_left (h : Runs p a x (two u v)) : Runs p (.left a) x u := by
  obtain ⟨n, h⟩ := h; exact ⟨n+1, by simp [run, h]⟩
theorem r_right (h : Runs p a x (two u v)) : Runs p (.right a) x v := by
  obtain ⟨n, h⟩ := h; exact ⟨n+1, by simp [run, h]⟩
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

/-! ## Descriptions: rules as built things -/

def mark (m : Mark) : Built X := quale (.inl m)

def describe : Rule X → Built X
  | .whole => two (mark .whole) (mark .whole)
  | .keep t => two (mark .keep) t
  | .unite a b => two (mark .unite) (two (describe a) (describe b))
  | .left a => two (mark .left) (describe a)
  | .right a => two (mark .right) (describe a)
  | .same a b c d => two (mark .same) (two (two (describe a) (describe b)) (two (describe c) (describe d)))
  | .again a => two (mark .again) (describe a)

/-- What the reader is shown: the system's description, the part being read, and what shows. -/
def shown (d e x : Built X) : Built X := two d (two e x)

/-! ## The reader -/
def D : Rule X := .left .whole
def M : Rule X := .left (.left (.right .whole))
def Arg : Rule X := .right (.left (.right .whole))
def S : Rule X := .right (.right .whole)
/-- Read the part found at `a`, with the same description and the same showing. -/
def rd (a : Rule X) : Rule X := .again (.unite D (.unite a S))
def pick (m : Mark) (c d : Rule X) : Rule X := .same M (.keep (mark m)) c d

def reader : Rule X :=
  pick .whole S <|
  pick .keep Arg <|
  pick .unite (.unite (rd (.left Arg)) (rd (.right Arg))) <|
  pick .left (.left (rd Arg)) <|
  pick .right (.right (rd Arg)) <|
  pick .same (.same (rd (.left (.left Arg))) (rd (.right (.left Arg)))
                    (rd (.left (.right Arg))) (rd (.right (.right Arg)))) <|
  .again (.unite D (.unite D (rd Arg)))

section
variable {p a c e : Rule X} {d x g u v : Built X} {s m : Mark} {n : Nat}

theorem r_S : Runs p S (shown d g x) x := r_right (r_right r_whole)
theorem r_D : Runs p D (shown d g x) d := r_left r_whole
theorem r_Arg : Runs p Arg (shown d (two u v) x) v := r_right (r_left (r_right r_whole))
theorem r_M : Runs p M (shown d (two u v) x) u := r_left (r_left (r_right r_whole))

theorem r_pick (k : Runs p (if s = m then c else e) (shown d (two (mark s) g) x) v) :
    Runs p (pick m c e) (shown d (two (mark s) g) x) v := by
  refine r_same r_M r_keep ?_
  by_cases h : s = m <;> simpa [sameQuale, mark, h] using k

theorem r_rd (h : Runs p a (shown d g x) u) (k : Runs p p (shown d u x) v) :
    Runs p (rd a) (shown d g x) v := r_again (r_unite r_D (r_unite h r_S)) k

/-- Reading gives whatever the described system gives. -/
theorem reader_complete (p e : Rule X) (x v : Built X) (h : Runs p e x v) :
    Runs reader reader (shown (describe p) (describe e) x) v := by
  obtain ⟨n, h⟩ := h
  induction n generalizing e x v with
  | zero => simp [run] at h
  | succ n ih =>
    cases e with
    | whole => simp only [run, Option.some.injEq] at h; subst h; exact r_pick (by simpa using r_S)
    | keep t =>
      simp only [run, Option.some.injEq] at h; subst h
      exact r_pick (by simpa using r_pick (by simpa using r_Arg))
    | unite a b =>
      simp only [run, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, w, hw, rfl⟩ := h
      refine r_pick ?_; simp only [reduceCtorEq, if_false]
      refine r_pick ?_; simp only [reduceCtorEq, if_false]
      refine r_pick ?_; simp only [if_true]
      exact r_unite (r_rd (r_left r_Arg) (ih _ _ _ hu)) (r_rd (r_right r_Arg) (ih _ _ _ hw))
    | left a =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      cases u with
      | quale _ => simp at e
      | two u w =>
        simp only [Option.some.injEq] at e; subst e
        iterate 3 (refine r_pick ?_; simp only [reduceCtorEq, if_false])
        refine r_pick ?_; simp only [if_true]
        exact r_left (r_rd r_Arg (ih _ _ _ hu))
    | right a =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      cases u with
      | quale _ => simp at e
      | two u w =>
        simp only [Option.some.injEq] at e; subst e
        iterate 4 (refine r_pick ?_; simp only [reduceCtorEq, if_false])
        refine r_pick ?_; simp only [if_true]
        exact r_right (r_rd r_Arg (ih _ _ _ hu))
    | same a b c d =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, e⟩ := h
      iterate 5 (refine r_pick ?_; simp only [reduceCtorEq, if_false])
      refine r_pick ?_; simp only [if_true]
      refine r_same (r_rd (r_left (r_left r_Arg)) (ih _ _ _ hu))
        (r_rd (r_right (r_left r_Arg)) (ih _ _ _ hw)) ?_
      split at e <;> rename_i q <;> simp only [q, if_true, if_false, Bool.false_eq_true]
      · exact r_rd (r_left (r_right r_Arg)) (ih _ _ _ e)
      · exact r_rd (r_right (r_right r_Arg)) (ih _ _ _ e)
    | again a =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      iterate 6 (refine r_pick ?_; simp only [reduceCtorEq, if_false])
      exact r_again (r_unite r_D (r_unite r_D (r_rd r_Arg (ih _ _ _ hu)))) (ih _ _ _ e)

/-! Going back: nothing comes of reading that the described system does not give. -/

theorem i_pick (h : run p n (pick m c e) (shown d (two (mark s) g) x) = some v) :
    ∃ k < n, run p k (if s = m then c else e) (shown d (two (mark s) g) x) = some v := by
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
    have := one_result ⟨n, hw⟩ (r_unite r_D (r_unite ha r_S))
    subst this; exact ⟨n, by omega, e⟩

theorem reader_sound (p : Rule X) (n : Nat) : ∀ e x v,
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
        obtain ⟨i, li, hu⟩ := i_rd (r_left r_Arg) hu
        obtain ⟨j, lj, hw⟩ := i_rd (r_right r_Arg) hw
        exact r_unite (ih i (by omega) _ _ _ hu) (ih j (by omega) _ _ _ hw)
    | left a =>
      obtain ⟨k1, l1, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k2, l2, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k3, l3, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k4, l4, h⟩ := i_pick h; simp only [if_true] at h
      cases k4 with
      | zero => simp [run] at h
      | succ k =>
        simp only [run, Option.bind_eq_some_iff] at h
        obtain ⟨u, hu, e⟩ := h
        obtain ⟨i, li, hu⟩ := i_rd r_Arg hu
        cases u with
        | quale _ => simp at e
        | two u w => simp only [Option.some.injEq] at e; subst e; exact r_left (ih i (by omega) _ _ _ hu)
    | right a =>
      obtain ⟨k1, l1, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k2, l2, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k3, l3, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k4, l4, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k5, l5, h⟩ := i_pick h; simp only [if_true] at h
      cases k5 with
      | zero => simp [run] at h
      | succ k =>
        simp only [run, Option.bind_eq_some_iff] at h
        obtain ⟨u, hu, e⟩ := h
        obtain ⟨i, li, hu⟩ := i_rd r_Arg hu
        cases u with
        | quale _ => simp at e
        | two u w => simp only [Option.some.injEq] at e; subst e; exact r_right (ih i (by omega) _ _ _ hu)
    | same a b c d =>
      obtain ⟨k1, l1, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k2, l2, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k3, l3, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k4, l4, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k5, l5, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k6, l6, h⟩ := i_pick h; simp only [if_true] at h
      cases k6 with
      | zero => simp [run] at h
      | succ k =>
        simp only [run, Option.bind_eq_some_iff] at h
        obtain ⟨u, hu, w, hw, e⟩ := h
        obtain ⟨i, li, hu⟩ := i_rd (r_left (r_left r_Arg)) hu
        obtain ⟨j, lj, hw⟩ := i_rd (r_right (r_left r_Arg)) hw
        refine r_same (ih i (by omega) _ _ _ hu) (ih j (by omega) _ _ _ hw) ?_
        split at e <;> rename_i q <;> simp only [q, if_true, if_false, Bool.false_eq_true]
        · obtain ⟨l, ll, e⟩ := i_rd (r_left (r_right r_Arg)) e
          exact ih l (by omega) _ _ _ e
        · obtain ⟨l, ll, e⟩ := i_rd (r_right (r_right r_Arg)) e
          exact ih l (by omega) _ _ _ e
    | again a =>
      obtain ⟨k1, l1, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k2, l2, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k3, l3, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k4, l4, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k5, l5, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨k6, l6, h⟩ := i_pick h; simp only [reduceCtorEq, if_false] at h
      cases k6 with
      | zero => simp [run] at h
      | succ k =>
        simp only [run, Option.bind_eq_some_iff] at h
        obtain ⟨w, hw, e⟩ := h
        cases k with
        | zero => simp [run] at hw
        | succ k =>
          simp only [run, Option.bind_eq_some_iff, Option.some.injEq] at hw
          obtain ⟨w1, h1, w2, h2, rfl⟩ := hw
          cases one_result ⟨k, h1⟩ r_D
          cases k with
          | zero => simp [run] at h2
          | succ k =>
            simp only [run, Option.bind_eq_some_iff, Option.some.injEq] at h2
            obtain ⟨w3, h3, w4, h4, rfl⟩ := h2
            cases one_result ⟨k, h3⟩ r_D
            obtain ⟨i, li, h4⟩ := i_rd r_Arg h4
            exact r_again (ih i (by omega) _ _ _ h4) (ih _ (by omega) _ _ _ e)
end

/-! ## Results -/

/-- The system a description stands for, as read by the reader. -/
def StandsFor (d : Built X) (x v : Built X) : Prop := System reader (shown d d x) v

/-- Every system is what its description stands for. -/
theorem read_back (p : Rule X) (x v : Built X) : StandsFor (describe p) x v ↔ System p x v :=
  ⟨fun ⟨n, h⟩ => reader_sound p n p x v h, reader_complete p p x v⟩

/-- The reader is itself such a system: reading its own description gives itself back. -/
theorem reads_itself (x v : Built X) : StandsFor (describe reader) x v ↔ System reader x v :=
  read_back reader x v

/-- The reader reading itself, `n` deep. -/
def stack : Nat → Built X → Built X
  | 0, x => x
  | n+1, x => shown (describe reader) (describe reader) (stack n x)
theorem any_depth (n : Nat) (x v : Built X) : System reader (stack n x) v ↔ System reader x v := by
  induction n with
  | zero => rfl
  | succ n ih => exact (reads_itself _ _).trans ih

/-! ## Any finite system fits -/
def switch (k : Rule X) (other : Built X) : List X → (X → Rule X) → Rule X
  | [], _ => .keep other
  | a :: l, g => .same k (.keep (quale (.inr a))) (g a) (switch k other l g)

theorem r_switch {p k : Rule X} {x v o : Built X} {a : X} {g : X → Rule X}
    (hk : Runs p k x (quale (.inr a))) (hg : Runs p (g a) x v) :
    ∀ l, a ∈ l → Runs p (switch k o l g) x v := by
  intro l; induction l with
  | nil => simp
  | cons b l ih =>
    intro h
    refine r_same hk r_keep ?_
    by_cases q : a = b
    · subst q; simpa [sameQuale] using hg
    · simpa [sameQuale, q] using ih (by simpa [q] using h)

def table (l : List X) (f : X → X → X) : Rule X :=
  switch (.left .whole) (mark .whole) l fun a =>
    switch (.right .whole) (mark .whole) l fun b => .keep (quale (.inr (f a b)))

/-- `X` finite: all the quales of all the places. Any two-place uniting `f` has a
description that the one reader reads back exactly. -/
theorem any_finite [Fintype X] (f : X → X → X) : ∃ d : Built X, ∀ a b v,
    StandsFor d (two (quale (.inr a)) (quale (.inr b))) v ↔ v = quale (.inr (f a b)) := by
  classical
  obtain ⟨l, hl⟩ : ∃ l : List X, ∀ a, a ∈ l :=
    ⟨Finset.univ.toList, fun a => Finset.mem_toList.2 (Finset.mem_univ a)⟩
  refine ⟨describe (table l f), fun a b v => (read_back _ _ _).trans ?_⟩
  have : System (table l f) (two (quale (.inr a)) (quale (.inr b))) (quale (.inr (f a b))) :=
    r_switch (r_left r_whole) (r_switch (r_right r_whole) r_keep l (hl b)) l (hl a)
  exact ⟨fun h => one_result h this, fun h => h ▸ this⟩

/-- Size of the reader's own description, in quales. -/
def size : Built X → Nat | quale _ => 1 | two a b => size a + size b
#eval size (describe (reader : Rule Empty))
#print axioms read_back
#print axioms reads_itself
#print axioms any_depth
#print axioms any_finite
end Kamea.SelfDescription
