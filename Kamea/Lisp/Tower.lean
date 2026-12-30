import Kamea.Lisp.Basic

/-! # The Lisp in itself, and the tower
`interp p` is a program of the Lisp that holds `p` as data and interprets it. The interpreter
is written in the same forms it interprets. `tower_correct`: interpret the interpreter
interpreting ... to any height, and the program does exactly what it did: the same value,
the same error, or running for ever.

* Values stand for themselves: an atom for an atom, a pair for a pair, a function for a
  function. So the interpreter needs no marks, and an error is passed up by being the same
  error one level down.
* Programs are written as data with one atom to name each form (`Names`).
* `p` must be closed: every variable in it has a binder. -/
set_option linter.unusedSectionVars false
namespace Kamea.Lisp

/-! ## Programs as data -/
inductive Form | quote | here | out | lam | app | ite | car | cdr | pairp | cons | eq
  deriving DecidableEq
/-- Atoms that name the forms, a different one for each. -/
class Names (A : Type) where
  name : Form → A
  inj : ∀ {f g}, name f = name g → f = g

variable {A : Type} [DecidableEq A] [Truth A] [Names A]
open Names

def nm (f : Form) : Data A := .atom (name f)
def repVar : Nat → Data A
  | 0 => .pair (nm .here) (nm .here)
  | n+1 => .pair (nm .out) (repVar n)
def Un.form : Un → Form | .car => .car | .cdr => .cdr | .pairp => .pairp
def Bin.form : Bin → Form | .cons => .cons | .eq => .eq
def rep : Prog A → Data A
  | .quote d => .pair (nm .quote) d
  | .var n => repVar n
  | .lam b => .pair (nm .lam) (rep b)
  | .app f x => .pair (nm .app) (.pair (rep f) (rep x))
  | .ite c t e => .pair (nm .ite) (.pair (rep c) (.pair (rep t) (rep e)))
  | .un o a => .pair (nm o.form) (rep a)
  | .bin o a b => .pair (nm o.form) (.pair (rep a) (rep b))

/-! ## The interpreter
Variable 0 is the variables of the program, 1 the program, 2 the interpreter itself. -/
def is' (f : Form) (c d : Prog A) : Prog A :=
  .ite (.bin .eq (.un .car (.var 1)) (.quote (nm f))) c d
def call (self p e : Prog A) : Prog A := .app (.app (.app self self) p) e
def body : Prog A :=
  let r : Prog A := .un .cdr (.var 1)          -- what follows the form's name
  let e : Prog A := .var 0
  let on (p : Prog A) : Prog A := call (.var 2) p e
  let fst : Prog A := .un .car r
  let snd : Prog A := .un .cdr r
  is' .quote r <|
  is' .here (.un .car e) <|
  is' .out (call (.var 2) r (.un .cdr e)) <|
  is' .lam (.lam (call (.var 3) (.un .cdr (.var 2)) (.bin .cons (.var 0) (.var 1)))) <|
  is' .app (.app (on fst) (on snd)) <|
  is' .ite (.ite (on fst) (on (.un .car snd)) (on (.un .cdr snd))) <|
  is' .car (.un .car (on r)) <|
  is' .cdr (.un .cdr (on r)) <|
  is' .pairp (.un .pairp (on r)) <|
  is' .cons (.bin .cons (on fst) (on snd)) <|
  .bin .eq (on fst) (on snd)
def self : Prog A := .lam (.lam (.lam body))
/-- `p`, interpreted. -/
def interp (p : Prog A) : Prog A := call self (.quote (rep p)) falseP
def tower : Nat → Prog A → Prog A
  | 0, p => p
  | n+1, p => interp (tower n p)

/-! ## The language as a calculation
Fuel is spent only when a function is entered, so each part of `body` is an equation. -/
def andThen : Option (Res A) → (Val A → Option (Res A)) → Option (Res A)
  | none, _ => none
  | some (.err e), _ => some (.err e)
  | some (.val v), k => k v
def enter (ap : Env A → Prog A → Option (Res A)) : Val A → Val A → Option (Res A)
  | .fn b ρ, w => ap (.cons w ρ) b
  | v, _ => some (.err (.notFn v))
def choose (v : Val A) (t e : Option (Res A)) : Option (Res A) :=
  match v with
  | .atom a => if a = Truth.tt then t else if a = Truth.ff then e else some (.err (.notTruth v))
  | v => some (.err (.notTruth v))
def ev1 (ap : Env A → Prog A → Option (Res A)) (ρ : Env A) : Prog A → Option (Res A)
  | .quote d => some (.val d.toVal)
  | .var n => some (ρ.get n)
  | .lam b => some (.val (.fn b ρ))
  | .app f x => andThen (ev1 ap ρ f) fun v => andThen (ev1 ap ρ x) fun w => enter ap v w
  | .ite c t e => andThen (ev1 ap ρ c) fun v => choose v (ev1 ap ρ t) (ev1 ap ρ e)
  | .un o a => andThen (ev1 ap ρ a) fun v => some (o.on v)
  | .bin o a b => andThen (ev1 ap ρ a) fun v => andThen (ev1 ap ρ b) fun w => some (o.on v w)
/-- With fuel `n`. -/
def calc' : Nat → Env A → Prog A → Option (Res A)
  | 0 => fun _ _ => none
  | n+1 => ev1 (calc' n)

omit [DecidableEq A] [Truth A] [Names A] in
theorem andThen_some {o : Option (Res A)} {k r} : andThen o k = some r ↔
    (∃ e, o = some (.err e) ∧ r = .err e) ∨ ∃ v, o = some (.val v) ∧ k v = some r := by
  rcases o with _ | v | e <;> simp [andThen, eq_comm]
omit [Names A] in
theorem choose_some {v : Val A} {t e : Option (Res A)} {r} (h : choose v t e = some r) :
    (v = .atom Truth.tt ∧ t = some r) ∨ (v = .atom Truth.ff ∧ e = some r) ∨
    (v ≠ .atom Truth.tt ∧ v ≠ .atom Truth.ff ∧ r = .err (.notTruth v)) := by
  cases v with
  | atom a =>
    by_cases k : a = Truth.tt
    · left; simpa [choose, k] using h
    · by_cases k' : a = Truth.ff
      · right; left; subst k'; simpa [choose, k] using h
      · right; right; simpa [choose, k, k', eq_comm] using h
  | _ => right; right; simpa [choose, eq_comm] using h
omit [Names A] in
@[simp] theorem choose_tt {t e : Option (Res A)} : choose (.atom Truth.tt) t e = t := by simp [choose]
omit [Names A] in
@[simp] theorem choose_ff {t e : Option (Res A)} : choose (.atom Truth.ff) t e = e := by
  simp [choose, (Truth.ne (A := A)).symm]
omit [Names A] in
theorem choose_bad {v : Val A} {t e : Option (Res A)} (h : v ≠ .atom Truth.tt)
    (h' : v ≠ .atom Truth.ff) : choose v t e = some (.err (.notTruth v)) := by
  cases v with
  | atom a =>
    have k : a ≠ Truth.tt := fun k => h (by rw [k])
    have k' : a ≠ Truth.ff := fun k => h' (by rw [k])
    simp [choose, k, k']
  | _ => rfl

omit [Names A] in
theorem ev1_mono {ap ap' : Env A → Prog A → Option (Res A)}
    (h : ∀ ρ p r, ap ρ p = some r → ap' ρ p = some r) (ρ : Env A) (p : Prog A) :
    ∀ r, ev1 ap ρ p = some r → ev1 ap' ρ p = some r := by
  have st {o o' : Option (Res A)} {k k' : Val A → Option (Res A)} {r}
      (h1 : ∀ r, o = some r → o' = some r) (h2 : ∀ v r, k v = some r → k' v = some r)
      (h : andThen o k = some r) : andThen o' k' = some r := by
    rcases andThen_some.1 h with ⟨e, q, rfl⟩ | ⟨v, q, q'⟩
    · rw [h1 _ q]; rfl
    · rw [h1 _ q]; exact h2 _ _ q'
  induction p with
  | app f x i1 i2 =>
    refine fun r => st i1 fun v r => st i2 fun w r k => ?_
    cases v with
    | fn b σ => exact h _ _ _ k
    | _ => exact k
  | ite c t e i1 i2 i3 =>
    refine fun r => st i1 fun v r k => ?_
    rcases choose_some k with ⟨rfl, q⟩ | ⟨rfl, q⟩ | ⟨a, b, rfl⟩
    · rw [choose_tt]; exact i2 _ q
    · rw [choose_ff]; exact i3 _ q
    · exact choose_bad a b
  | un o a i1 => exact fun r => st i1 fun _ _ k => k
  | bin o a b i1 i2 => exact fun r => st i1 fun _ _ => st i2 fun _ _ k => k
  | _ => exact fun _ k => k
omit [Names A] in
theorem calc_succ : ∀ n (ρ : Env A) p r, calc' n ρ p = some r → calc' (n+1) ρ p = some r
  | 0, _, _, _, h => by simp [calc'] at h
  | n+1, ρ, p, r, h => ev1_mono (calc_succ n) ρ p r h
omit [Names A] in
theorem calc_mono {n m : Nat} (h : n ≤ m) {ρ : Env A} {p r} (k : calc' n ρ p = some r) :
    calc' m ρ p = some r := by
  induction h with
  | refl => exact k
  | step _ ih => exact calc_succ _ _ _ _ ih
omit [Names A] in
theorem calc_sound : ∀ n (ρ : Env A) p r, calc' n ρ p = some r → Ev ρ p r := by
  intro n
  induction n with
  | zero => intro ρ p r h; simp [calc'] at h
  | succ n ih =>
    intro ρ p
    induction p with
    | quote d => intro r h; cases h; exact .quote
    | var k => intro r h; cases h; exact .var
    | lam b => intro r h; cases h; exact .lam
    | app f x i1 i2 =>
      intro r h
      rcases andThen_some.1 h with ⟨e, q, rfl⟩ | ⟨v, q, h⟩
      · exact .app_e1 (i1 _ q)
      rcases andThen_some.1 h with ⟨e, q', rfl⟩ | ⟨w, q', h⟩
      · exact .app_e2 (i1 _ q) (i2 _ q')
      cases v with
      | fn b σ => exact .app (i1 _ q) (i2 _ q') (ih _ _ _ h)
      | atom a => cases h; exact .app_no (i1 _ q) (i2 _ q') (by simp)
      | pair a b => cases h; exact .app_no (i1 _ q) (i2 _ q') (by simp)
    | ite c t e i1 i2 i3 =>
      intro r h
      rcases andThen_some.1 h with ⟨e, q, rfl⟩ | ⟨v, q, h⟩
      · exact .ite_e (i1 _ q)
      rcases choose_some h with ⟨rfl, k⟩ | ⟨rfl, k⟩ | ⟨a, b, rfl⟩
      · exact .ite_yes (i1 _ q) (i2 _ k)
      · exact .ite_no (i1 _ q) (i3 _ k)
      · exact .ite_bad (i1 _ q) a b
    | un o a i1 =>
      intro r h
      rcases andThen_some.1 h with ⟨e, q, rfl⟩ | ⟨v, q, h⟩
      · exact .un_e (i1 _ q)
      · cases h; exact .un (i1 _ q)
    | bin o a b i1 i2 =>
      intro r h
      rcases andThen_some.1 h with ⟨e, q, rfl⟩ | ⟨v, q, h⟩
      · exact .bin_e1 (i1 _ q)
      rcases andThen_some.1 h with ⟨e, q', rfl⟩ | ⟨w, q', h⟩
      · exact .bin_e2 (i1 _ q) (i2 _ q')
      · cases h; exact .bin (i1 _ q) (i2 _ q')

/-! ## Each part of the interpreter, as an equation -/
def selfV' : Val A := .fn (.lam (.lam body)) .nil
/-- The interpreter's own variables, with `u` for the program's and `d` the program. -/
def at3 (u : Val A) (d : Data A) : Env A := .cons u (.cons d.toVal (.cons selfV' .nil))
/-- Interpreting `d` with fuel `n`. -/
def M (n : Nat) (d : Data A) (u : Val A) : Option (Res A) := calc' n (at3 u d) body

theorem call_eq {n : Nat} {ρ : Env A} {s p e : Prog A} {d : Data A} {u : Val A}
    (hs : ev1 (calc' n) ρ s = some (.val selfV'))
    (hp : ev1 (calc' n) ρ p = some (.val d.toVal)) (he : ev1 (calc' n) ρ e = some (.val u)) :
    ev1 (calc' n) ρ (call s p e) = M n d u := by
  simp only [call, ev1, hs, hp, he, andThen]
  cases n <;> rfl
@[simp] theorem name_eq {f g : Form} : (name f : A) = name g ↔ f = g := ⟨inj, fun h => h ▸ rfl⟩
theorem is_eq {n : Nat} {u : Val A} {f g : Form} {x : Data A} {c d : Prog A} :
    ev1 (calc' n) (at3 u (.pair (nm g) x)) (is' f c d) =
      if g = f then ev1 (calc' n) (at3 u (.pair (nm g) x)) c
      else ev1 (calc' n) (at3 u (.pair (nm g) x)) d := by
  by_cases h : g = f <;>
    simp [is', ev1, andThen, at3, Env.get, Data.toVal, nm, Un.on, Bin.on, truth, h]

section
variable {n : Nat} {u : Val A}
theorem m_quote {d} : M (n+1) (.pair (nm .quote) d) u = some (.val d.toVal) := by
  simp only [M, calc', body, is_eq, if_true]; rfl
theorem m_here {x} {v w : Val A} : M (n+1) (.pair (nm .here) x) (.pair v w) = some (.val v) := by
  simp only [M, calc', body, is_eq, if_true, reduceCtorEq, if_false]; rfl
theorem m_out {d} {v w : Val A} : M (n+1) (.pair (nm .out) d) (.pair v w) = M n d w := by
  simp only [M, calc', body, is_eq, if_true, reduceCtorEq, if_false]
  exact call_eq rfl rfl rfl
/-- What a function becomes: one that goes on interpreting. -/
def lamV (d : Data A) (u : Val A) : Val A :=
  .fn (call (.var 3) (.un .cdr (.var 2)) (.bin .cons (.var 0) (.var 1))) (at3 u (.pair (nm .lam) d))
theorem m_lam {d} : M (n+1) (.pair (nm .lam) d) u = some (.val (lamV d u)) := by
  simp only [M, calc', body, is_eq, if_true, reduceCtorEq, if_false]; rfl
theorem enter_lam {d} {w : Val A} : enter (calc' (n+1)) (lamV d u) w = M n d (.pair w u) :=
  call_eq rfl rfl rfl
theorem m_app {f x} : M (n+1) (.pair (nm .app) (.pair f x)) u =
    andThen (M n f u) fun v => andThen (M n x u) fun w => enter (calc' n) v w := by
  simp only [M, calc', body, is_eq, if_true, reduceCtorEq, if_false]
  rw [ev1, call_eq (d := f) (u := u) rfl rfl rfl, call_eq (d := x) (u := u) rfl rfl rfl]; rfl
theorem m_ite {c t e} : M (n+1) (.pair (nm .ite) (.pair c (.pair t e))) u =
    andThen (M n c u) fun v => choose v (M n t u) (M n e u) := by
  simp only [M, calc', body, is_eq, if_true, reduceCtorEq, if_false]
  rw [ev1, call_eq (d := c) (u := u) rfl rfl rfl, call_eq (d := t) (u := u) rfl rfl rfl,
    call_eq (d := e) (u := u) rfl rfl rfl]; rfl
theorem m_un {o : Un} {a} : M (n+1) (.pair (nm o.form) a) u =
    andThen (M n a u) fun v => some (o.on v) := by
  cases o <;>
  · simp only [M, calc', body, is_eq, if_true, reduceCtorEq, if_false, Un.form]
    rw [ev1, call_eq (d := a) (u := u) rfl rfl rfl]; rfl
theorem m_bin {o : Bin} {a b} : M (n+1) (.pair (nm o.form) (.pair a b)) u =
    andThen (M n a u) fun v => andThen (M n b u) fun w => some (o.on v w) := by
  cases o <;>
  · simp only [M, calc', body, is_eq, if_true, reduceCtorEq, if_false, Bin.form]
    rw [ev1, call_eq (d := a) (u := u) rfl rfl rfl, call_eq (d := b) (u := u) rfl rfl rfl]; rfl
end

/-! ## What stands for what -/
def closedAt : Nat → Prog A → Prop
  | _, .quote _ => True
  | k, .var n => n < k
  | k, .lam b => closedAt (k+1) b
  | k, .app f x => closedAt k f ∧ closedAt k x
  | k, .ite c t e => closedAt k c ∧ closedAt k t ∧ closedAt k e
  | k, .un _ a => closedAt k a
  | k, .bin _ a b => closedAt k a ∧ closedAt k b
def Env.len : Env A → Nat | .nil => 0 | .cons _ ρ => ρ.len + 1

mutual
/-- `w`, in the interpreter, stands for `v`: the same, but for functions. -/
inductive VR : Val A → Val A → Prop
  | atom {a} : VR (.atom a) (.atom a)
  | pair {x y x' y'} : VR x x' → VR y y' → VR (.pair x y) (.pair x' y')
  | fn {b ρ u} : ER ρ u → closedAt (ρ.len + 1) b → VR (.fn b ρ) (lamV (rep b) u)
/-- A list stands for the variables. -/
inductive ER : Env A → Val A → Prop
  | nil {w} : ER .nil w
  | cons {v w ρ u} : VR v w → ER ρ u → ER (.cons v ρ) (.pair w u)
end
inductive RR : Res A → Res A → Prop
  | val {v w} : VR v w → RR (.val v) (.val w)
  | unbound : RR (.err .unbound) (.err .unbound)
  | notFn {v w} : VR v w → RR (.err (.notFn v)) (.err (.notFn w))
  | notPair {v w} : VR v w → RR (.err (.notPair v)) (.err (.notPair w))
  | notAtom {v w} : VR v w → RR (.err (.notAtom v)) (.err (.notAtom w))
  | notTruth {v w} : VR v w → RR (.err (.notTruth v)) (.err (.notTruth w))

theorem VR.data : ∀ d : Data A, VR d.toVal d.toVal
  | .atom _ => .atom
  | .pair x y => .pair (VR.data x) (VR.data y)
theorem VR.un {v w : Val A} (h : VR v w) (o : Un) : RR (o.on v) (o.on w) := by
  cases h with
  | atom => cases o <;> first | exact .notPair .atom | exact .val .atom
  | pair a b => cases o <;> first | exact .val a | exact .val b | exact .val .atom
  | fn a b => cases o <;> first | exact .notPair (.fn a b) | exact .val .atom
theorem VR.bin {v w v' w' : Val A} (h : VR v w) (h' : VR v' w') (o : Bin) :
    RR (o.on v v') (o.on w w') := by
  cases o with
  | cons => exact .val (.pair h h')
  | eq =>
    cases h with
    | atom => cases h' with
      | atom => exact .val .atom
      | pair a b => exact .notAtom (.pair a b)
      | fn a b => exact .notAtom (.fn a b)
    | pair a b => cases h' <;> exact .notAtom (.pair a b)
    | fn a b => cases h' <;> exact .notAtom (.fn a b)
theorem VR.atom_iff {v w : Val A} (h : VR v w) (a : A) : v = .atom a ↔ w = .atom a := by
  cases h <;> simp [lamV]

theorem m_var : ∀ (k : Nat) (ρ : Env A) (u : Val A) (n : Nat), ER ρ u → k < ρ.len → k < n →
    ∃ v w, ρ.get k = .val v ∧ M n (repVar k) u = some (.val w) ∧ VR v w
  | _, _, _, 0, _, _, h => by omega
  | _, .nil, _, _, _, h, _ => by simp [Env.len] at h
  | 0, .cons _ _, _, _+1, .cons h _, _, _ => ⟨_, _, rfl, m_here, h⟩
  | k+1, .cons _ ρ, _, n+1, .cons _ h, l, l' => by
    obtain ⟨v, w, a, b, c⟩ := m_var k ρ _ n h (by simp [Env.len] at l; omega) (by omega)
    exact ⟨v, w, a, m_out.trans b, c⟩

/-! ## It is right -/
theorem mu {n m : Nat} {d : Data A} {u r} (k : M n d u = some r) (h : n ≤ m) : M m d u = some r :=
  calc_mono h k
omit [DecidableEq A] [Truth A] [Names A] in
theorem aeq {o : Option (Res A)} {k : Val A → Option (Res A)} {v r} (h : o = some (.val v))
    (h' : k v = some r) : andThen o k = some r := by rw [h]; exact h'
omit [DecidableEq A] [Truth A] [Names A] in
theorem aerr {o : Option (Res A)} {k : Val A → Option (Res A)} {e} (h : o = some (.err e)) :
    andThen o k = some (.err e) := by rw [h]; rfl
theorem RR.isErr {e : Err A} {r} (h : RR (.err e) r) : ∃ e', r = .err e' := by
  cases h <;> exact ⟨_, rfl⟩

/-- Whatever the program does, the interpreter does. -/
theorem interp_complete {ρ : Env A} {p : Prog A} {r : Res A} (h : Ev ρ p r) :
    ∀ u, ER ρ u → closedAt ρ.len p → ∃ n r', M n (rep p) u = some r' ∧ RR r r' := by
  induction h with
  | quote => exact fun u _ _ => ⟨1, _, m_quote, .val (VR.data _)⟩
  | @var ρ k =>
    intro u hu hc
    obtain ⟨v, w, a, b, c⟩ := m_var k ρ u (k+1) hu hc (by omega)
    exact ⟨k+1, _, b, a ▸ .val c⟩
  | lam => exact fun u hu hc => ⟨1, _, m_lam, .val (.fn hu hc)⟩
  | app _ _ _ i1 i2 i3 =>
    intro u hu hc
    obtain ⟨a, _, h1, q1⟩ := i1 u hu hc.1
    obtain ⟨b, _, h2, q2⟩ := i2 u hu hc.2
    cases q1 with | val q1 => cases q2 with | val q2 => cases q1 with | fn he hb =>
    obtain ⟨c, r', h3, q3⟩ := i3 _ (.cons q2 he) hb
    exact ⟨a+b+c+2, r', m_app.trans (aeq (mu h1 (by omega)) (aeq (mu h2 (by omega))
      (enter_lam.trans (mu h3 (by omega))))), q3⟩
  | app_e1 _ i1 =>
    intro u hu hc
    obtain ⟨a, _, h1, q1⟩ := i1 u hu hc.1
    obtain ⟨e', rfl⟩ := q1.isErr
    exact ⟨a+1, _, m_app.trans (aerr h1), q1⟩
  | app_e2 _ _ i1 i2 =>
    intro u hu hc
    obtain ⟨a, _, h1, q1⟩ := i1 u hu hc.1
    obtain ⟨b, _, h2, q2⟩ := i2 u hu hc.2
    obtain ⟨e', rfl⟩ := q2.isErr
    cases q1 with | val q1 =>
    exact ⟨a+b+1, _, m_app.trans (aeq (mu h1 (by omega)) (aerr (mu h2 (by omega)))), q2⟩
  | app_no _ _ hv i1 i2 =>
    intro u hu hc
    obtain ⟨a, _, h1, q1⟩ := i1 u hu hc.1
    obtain ⟨b, _, h2, q2⟩ := i2 u hu hc.2
    cases q1 with | val q1 => cases q2 with | val q2 =>
    refine ⟨a+b+1, _, m_app.trans (aeq (mu h1 (by omega)) (aeq (mu h2 (by omega)) ?_)), .notFn q1⟩
    cases q1 with
    | fn _ _ => exact absurd rfl (hv _ _)
    | atom => rfl
    | pair _ _ => rfl
  | ite_e _ i1 =>
    intro u hu hc
    obtain ⟨a, _, h1, q1⟩ := i1 u hu hc.1
    obtain ⟨e', rfl⟩ := q1.isErr
    exact ⟨a+1, _, m_ite.trans (aerr h1), q1⟩
  | ite_no _ _ i1 i2 =>
    intro u hu hc
    obtain ⟨a, _, h1, q1⟩ := i1 u hu hc.1
    obtain ⟨b, r', h2, q2⟩ := i2 u hu hc.2.2
    cases q1 with | val q1 =>
    cases (q1.atom_iff _).1 rfl
    exact ⟨a+b+1, r', m_ite.trans (aeq (mu h1 (by omega)) (choose_ff.trans (mu h2 (by omega)))), q2⟩
  | ite_yes _ _ i1 i2 =>
    intro u hu hc
    obtain ⟨a, _, h1, q1⟩ := i1 u hu hc.1
    obtain ⟨b, r', h2, q2⟩ := i2 u hu hc.2.1
    cases q1 with | val q1 =>
    cases (q1.atom_iff _).1 rfl
    exact ⟨a+b+1, r', m_ite.trans (aeq (mu h1 (by omega)) (choose_tt.trans (mu h2 (by omega)))), q2⟩
  | ite_bad _ h h' i1 =>
    intro u hu hc
    obtain ⟨a, _, h1, q1⟩ := i1 u hu hc.1
    cases q1 with | val q1 =>
    exact ⟨a+1, _, m_ite.trans (aeq h1 (choose_bad (fun k => h ((q1.atom_iff _).2 k))
      (fun k => h' ((q1.atom_iff _).2 k)))), .notTruth q1⟩
  | un _ i1 =>
    intro u hu hc
    obtain ⟨a, _, h1, q1⟩ := i1 u hu hc
    cases q1 with | val q1 => exact ⟨a+1, _, m_un.trans (aeq h1 rfl), q1.un _⟩
  | un_e _ i1 =>
    intro u hu hc
    obtain ⟨a, _, h1, q1⟩ := i1 u hu hc
    obtain ⟨e', rfl⟩ := q1.isErr
    exact ⟨a+1, _, m_un.trans (aerr h1), q1⟩
  | bin _ _ i1 i2 =>
    intro u hu hc
    obtain ⟨a, _, h1, q1⟩ := i1 u hu hc.1
    obtain ⟨b, _, h2, q2⟩ := i2 u hu hc.2
    cases q1 with | val q1 => cases q2 with | val q2 =>
    exact ⟨a+b+1, _, m_bin.trans (aeq (mu h1 (by omega)) (aeq (mu h2 (by omega)) rfl)), q1.bin q2 _⟩
  | bin_e1 _ i1 =>
    intro u hu hc
    obtain ⟨a, _, h1, q1⟩ := i1 u hu hc.1
    obtain ⟨e', rfl⟩ := q1.isErr
    exact ⟨a+1, _, m_bin.trans (aerr h1), q1⟩
  | bin_e2 _ _ i1 i2 =>
    intro u hu hc
    obtain ⟨a, _, h1, q1⟩ := i1 u hu hc.1
    obtain ⟨b, _, h2, q2⟩ := i2 u hu hc.2
    obtain ⟨e', rfl⟩ := q2.isErr
    cases q1 with | val q1 =>
    exact ⟨a+b+1, _, m_bin.trans (aeq (mu h1 (by omega)) (aerr (mu h2 (by omega)))), q2⟩

/-- Whatever the interpreter does, the program does. So neither runs for ever alone. -/
theorem interp_sound : ∀ n (p : Prog A) (ρ : Env A) (u : Val A) (r' : Res A), ER ρ u →
    closedAt ρ.len p → M n (rep p) u = some r' → ∃ r, Ev ρ p r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p ρ u r' hu hc h
  cases n with
  | zero => simp [M, calc'] at h
  | succ n =>
  /- a part that gave `s` has a result, and `s` stands for it -/
  have part {q : Prog A} {s} (hq : closedAt ρ.len q) (k : M n (rep q) u = some s) :
      ∃ r, Ev ρ q r ∧ RR r s := by
    obtain ⟨r, hr⟩ := ih n (by omega) q ρ u s hu hq k
    obtain ⟨m, s', k', hs⟩ := interp_complete hr u hu hq
    have := (mu k (Nat.le_max_left n m)).symm.trans (mu k' (Nat.le_max_right n m))
    cases this; exact ⟨r, hr, hs⟩
  cases p with
  | quote d => exact ⟨_, .quote⟩
  | var k => exact ⟨_, .var⟩
  | lam b => exact ⟨_, .lam⟩
  | app f x =>
    rcases andThen_some.1 (m_app.symm.trans h) with ⟨e, k, _⟩ | ⟨v, k, h⟩ <;>
      obtain ⟨_, h1, q1⟩ := part hc.1 k
    · cases q1 <;> exact ⟨_, .app_e1 h1⟩
    rcases andThen_some.1 h with ⟨e, k, _⟩ | ⟨w, k, h⟩ <;> obtain ⟨_, h2, q2⟩ := part hc.2 k <;>
      cases q1 with | val q1 => ?_
    · cases q2 <;> exact ⟨_, .app_e2 h1 h2⟩
    cases q2 with | val q2 =>
    cases q1 with
    | atom => exact ⟨_, .app_no h1 h2 (by simp)⟩
    | pair _ _ => exact ⟨_, .app_no h1 h2 (by simp)⟩
    | fn he hb =>
      cases n with
      | zero => simp [enter, lamV, calc'] at h
      | succ n =>
        obtain ⟨r, hr⟩ := ih n (by omega) _ _ _ r' (.cons q2 he) hb (enter_lam.symm.trans h)
        exact ⟨r, .app h1 h2 hr⟩
  | ite c t e =>
    rcases andThen_some.1 (m_ite.symm.trans h) with ⟨e, k, _⟩ | ⟨v, k, h⟩ <;>
      obtain ⟨_, h1, q1⟩ := part hc.1 k
    · cases q1 <;> exact ⟨_, .ite_e h1⟩
    cases q1 with | val q1 =>
    rcases choose_some h with ⟨rfl, k'⟩ | ⟨rfl, k'⟩ | ⟨a, b, _⟩
    · cases (q1.atom_iff _).2 rfl; obtain ⟨r, h2, _⟩ := part hc.2.1 k'; exact ⟨r, .ite_yes h1 h2⟩
    · cases (q1.atom_iff _).2 rfl; obtain ⟨r, h2, _⟩ := part hc.2.2 k'; exact ⟨r, .ite_no h1 h2⟩
    · exact ⟨_, .ite_bad h1 (fun k => a ((q1.atom_iff _).1 k)) (fun k => b ((q1.atom_iff _).1 k))⟩
  | un o a =>
    rcases andThen_some.1 (m_un.symm.trans h) with ⟨e, k, _⟩ | ⟨v, k, h⟩ <;>
      obtain ⟨_, h1, q1⟩ := part (q := a) hc k
    · cases q1 <;> exact ⟨_, .un_e h1⟩
    · cases q1 with | val q1 => exact ⟨_, .un h1⟩
  | bin o a b =>
    rcases andThen_some.1 (m_bin.symm.trans h) with ⟨e, k, _⟩ | ⟨v, k, h⟩ <;>
      obtain ⟨_, h1, q1⟩ := part hc.1 k
    · cases q1 <;> exact ⟨_, .bin_e1 h1⟩
    rcases andThen_some.1 h with ⟨e, k, _⟩ | ⟨w, k, h⟩ <;> obtain ⟨_, h2, q2⟩ := part hc.2 k <;>
      cases q1 with | val q1 => ?_
    · cases q2 <;> exact ⟨_, .bin_e2 h1 h2⟩
    · cases q2 with | val q2 => exact ⟨_, .bin h1 h2⟩

/-! ## The tower -/
theorem interp_closed (p : Prog A) : closedAt 0 (interp p) := by
  simp [interp, call, self, body, is', falseP, closedAt]
theorem tower_closed {p : Prog A} (h : closedAt 0 p) : ∀ k, closedAt 0 (tower k p)
  | 0 => h
  | k+1 => interp_closed (tower k p)

/-- `interp p` is the interpreter at work on `p`. -/
theorem interp_calc (n : Nat) (p : Prog A) :
    calc' (n+1) .nil (interp p) = M n (rep p) (.atom Truth.ff) := call_eq rfl rfl rfl
/-- One level: every result of the program is stood for by a result of the interpreter ... -/
theorem interp_does {p : Prog A} (hc : closedAt 0 p) {r} (h : Ev .nil p r) :
    ∃ r', Ev .nil (interp p) r' ∧ RR r r' := by
  obtain ⟨n, r', k, q⟩ := interp_complete h (.atom Truth.ff) .nil hc
  exact ⟨r', calc_sound (n+1) _ _ _ ((interp_calc n p).trans k), q⟩
omit [Names A] in
theorem cu {n m : Nat} {ρ : Env A} {p r} (k : calc' n ρ p = some r) (h : n ≤ m+1) :
    ev1 (calc' m) ρ p = some r := calc_mono h k
omit [Names A] in
theorem Ev.calc {ρ : Env A} {p r} (h : Ev ρ p r) : ∃ n, calc' n ρ p = some r := by
  induction h with
  | quote | var | lam => exact ⟨1, rfl⟩
  | app _ _ _ i1 i2 i3 =>
    obtain ⟨a, i1⟩ := i1; obtain ⟨b, i2⟩ := i2; obtain ⟨c, i3⟩ := i3
    exact ⟨a+b+c+1, aeq (cu i1 (by omega)) (aeq (cu i2 (by omega)) (calc_mono (n := c) (m := a+b+c) (by omega) i3))⟩
  | app_e1 _ i1 => obtain ⟨a, i1⟩ := i1; exact ⟨a+1, aerr (cu i1 (by omega))⟩
  | app_e2 _ _ i1 i2 =>
    obtain ⟨a, i1⟩ := i1; obtain ⟨b, i2⟩ := i2
    exact ⟨a+b+1, aeq (cu i1 (by omega)) (aerr (cu i2 (by omega)))⟩
  | @app_no _ _ _ v _ _ _ hv i1 i2 =>
    obtain ⟨a, i1⟩ := i1; obtain ⟨b, i2⟩ := i2
    refine ⟨a+b+1, aeq (cu i1 (by omega)) (aeq (cu i2 (by omega)) ?_)⟩
    cases v with
    | fn b ρ => exact absurd rfl (hv b ρ)
    | _ => rfl
  | ite_e _ i1 => obtain ⟨a, i1⟩ := i1; exact ⟨a+1, aerr (cu i1 (by omega))⟩
  | ite_no _ _ i1 i2 =>
    obtain ⟨a, i1⟩ := i1; obtain ⟨b, i2⟩ := i2
    exact ⟨a+b+1, aeq (cu i1 (by omega)) (choose_ff.trans (cu i2 (by omega)))⟩
  | ite_yes _ _ i1 i2 =>
    obtain ⟨a, i1⟩ := i1; obtain ⟨b, i2⟩ := i2
    exact ⟨a+b+1, aeq (cu i1 (by omega)) (choose_tt.trans (cu i2 (by omega)))⟩
  | ite_bad _ h h' i1 => obtain ⟨a, i1⟩ := i1; exact ⟨a+1, aeq (cu i1 (by omega)) (choose_bad h h')⟩
  | un _ i1 => obtain ⟨a, i1⟩ := i1; exact ⟨a+1, aeq (cu i1 (by omega)) rfl⟩
  | un_e _ i1 => obtain ⟨a, i1⟩ := i1; exact ⟨a+1, aerr (cu i1 (by omega))⟩
  | bin _ _ i1 i2 =>
    obtain ⟨a, i1⟩ := i1; obtain ⟨b, i2⟩ := i2
    exact ⟨a+b+1, aeq (cu i1 (by omega)) (aeq (cu i2 (by omega)) rfl)⟩
  | bin_e1 _ i1 => obtain ⟨a, i1⟩ := i1; exact ⟨a+1, aerr (cu i1 (by omega))⟩
  | bin_e2 _ _ i1 i2 =>
    obtain ⟨a, i1⟩ := i1; obtain ⟨b, i2⟩ := i2
    exact ⟨a+b+1, aeq (cu i1 (by omega)) (aerr (cu i2 (by omega)))⟩
/-- ... and the interpreter has a result only if the program has. -/
theorem interp_only {p : Prog A} (hc : closedAt 0 p) {r'} (h : Ev .nil (interp p) r') :
    ∃ r, Ev .nil p r ∧ RR r r' := by
  obtain ⟨n, k⟩ := h.calc
  obtain ⟨r, hr⟩ := interp_sound n p .nil (.atom Truth.ff) r' .nil hc
    ((interp_calc n p).symm.trans (calc_mono (by omega) k))
  obtain ⟨s, hs, q⟩ := interp_does hc hr
  exact ⟨r, hr, Ev.one hs h ▸ q⟩

/-- Results with no function in them. -/
inductive Plain (A : Type)
  | val (d : Data A) | notFn (d : Data A) | notPair (d : Data A) | notAtom (d : Data A)
  | notTruth (d : Data A)
def Plain.res : Plain A → Res A
  | .val d => .val d.toVal
  | .notFn d => .err (.notFn d.toVal)
  | .notPair d => .err (.notPair d.toVal)
  | .notAtom d => .err (.notAtom d.toVal)
  | .notTruth d => .err (.notTruth d.toVal)
theorem VR.data_l : ∀ {d : Data A} {w}, VR d.toVal w → w = d.toVal
  | .atom _, _, .atom => rfl
  | .pair _ _, _, .pair a b => by rw [VR.data_l a, VR.data_l b]; rfl
theorem VR.data_r : ∀ {d : Data A} {v}, VR v d.toVal → v = d.toVal := by
  intro d
  induction d with
  | atom a => intro v h; exact (h.atom_iff a).2 rfl
  | pair x y ix iy =>
    intro v h
    generalize hw : (Data.pair x y).toVal = w at h
    cases h with
    | atom => cases hw
    | fn _ _ => cases hw
    | pair a b => cases hw; rw [ix a, iy b]
theorem RR.plain_l {q : Plain A} {r} (h : RR q.res r) : r = q.res := by
  cases q <;> (cases h; rename_i h; rw [VR.data_l h]; rfl)
theorem RR.plain_r {q : Plain A} {r} (h : RR r q.res) : r = q.res := by
  cases q <;> (generalize hw : Plain.res _ = w at h; cases h <;> cases hw; rename_i h; rw [VR.data_r h])

/-- **The tower.** To any height, a closed program has the same plain result: the same value,
or the same error with the same thing at fault. -/
theorem tower_correct {p : Prog A} (hc : closedAt 0 p) (q : Plain A) :
    ∀ k, Ev .nil (tower k p) q.res ↔ Ev .nil p q.res
  | 0 => Iff.rfl
  | k+1 => by
    rw [← tower_correct hc q k]
    constructor
    · intro h; obtain ⟨r, hr, s⟩ := interp_only (tower_closed hc k) h; rwa [s.plain_r] at hr
    · intro h; obtain ⟨r, hr, s⟩ := interp_does (tower_closed hc k) h; rwa [s.plain_l] at hr
/-- And it runs for ever exactly when the program does. -/
theorem tower_ends {p : Prog A} (hc : closedAt 0 p) :
    ∀ k, (∃ r, Ev .nil (tower k p) r) ↔ ∃ r, Ev .nil p r
  | 0 => Iff.rfl
  | k+1 => by
    rw [← tower_ends hc k]
    exact ⟨fun ⟨_, h⟩ => let ⟨r, hr, _⟩ := interp_only (tower_closed hc k) h; ⟨r, hr⟩,
      fun ⟨_, h⟩ => let ⟨r, hr, _⟩ := interp_does (tower_closed hc k) h; ⟨r, hr⟩⟩
/-- All of it standing on the seven abilities. -/
theorem tower_on_the_base {p : Prog A} (hc : closedAt 0 p) (q : Plain A) (k : Nat) :
    SelfDescription.System (lisp A) (shown (tower k p) .nil) (encR q.res) ↔ Ev .nil p q.res :=
  (lisp_correct _ _ _).trans (tower_correct hc q k)

/-! ## Something to run: see `Kamea/Lisp/TowerRuns.lean` and `Kamea/Lisp/TowerRunsNo.lean` -/
instance : Truth (Form ⊕ Bool) := ⟨.inr true, .inr false, by simp⟩
instance : Names (Form ⊕ Bool) := ⟨.inl, fun h => by simpa using h⟩
def ab' (b : Bool) : Data (Form ⊕ Bool) := .pair (.atom (.inr true)) (.atom (.inr b))
def alike' (b : Bool) : Prog (Form ⊕ Bool) := .app (.app equal (.quote (ab' true))) (.quote (ab' b))

#print axioms tower_correct
#print axioms tower_ends
#print axioms tower_on_the_base
end Kamea.Lisp
