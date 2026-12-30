import Kamea.Lisp.Tower

/-! # An interpreter that settles its own language
`interp` (`Kamea/Lisp/Tower.lean`) takes `if`, errors and the odd cases from the level below. `explicit`
takes none of these. It is written so as never to come to a case the core does not cover.

**A machine** (`Host`) shares the core of the Lisp with us: what each form does where it
applies. Everywhere else it may do anything at all: `car` of an atom, `if` of a pair, a pair
applied, `pair?` of a function, a variable with no binder. It may give any value or none, or
several, and `if` may take either branch. It sees the case in hand and not the rest of the run.

* `explicit_anywhere`: on EVERY machine, `explicit p` gives exactly what `p` gives in our
  language, errors written out.
* `explicit_settles`: so if `explicit` is right about the machine it runs on, the machine's
  language is ours. `ours_fits`: and it is right about ours.

Assumed, not settled: the core, with lexical scope; arguments evaluated before the call
(`Kamea/Lisp/Order.lean` settles that); which atoms are true and false in a test (`Kamea/Lisp/If.lean` does);
how programs are written as data. Languages are
compared by the function-free values programs have; an error and a run without end count
alike there. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace Kamea.Lisp
open Names

/-- What marks a value as data, and what names an error. -/
inductive Mk | atom | pair | fn | err | unbound | notFn | notPair | notAtom | notTruth
  deriving DecidableEq
class Marks (A : Type) where
  mark : Mk → A
  inj : ∀ {f g}, mark f = mark g → f = g
variable {A : Type} [DecidableEq A] [Truth A] [Names A] [Marks A]
@[simp] theorem mk_eq {f g : Mk} : (Marks.mark f : A) = Marks.mark g ↔ f = g :=
  ⟨Marks.inj, fun h => h ▸ rfl⟩

/-! ## Machines -/
/-- Where the core is silent. -/
inductive Site (A : Type)
  | var (n : Nat) (ρ : Env A) | app (v w : Val A) | ite (v : Val A)
  | un (o : Un) (v : Val A) | eq (v w : Val A)
structure Host (A : Type) where
  /-- What may be given there. -/
  say : Site A → Val A → Prop
  /-- Which branches `if` may take on what is neither true nor false. -/
  pick : Val A → Bool → Prop

section
variable (H : Host A)
def enterH (ap : Env A → Prog A → Val A → Prop) : Val A → Val A → Val A → Prop
  | .fn b ρ, w, o => ap (.cons w ρ) b o
  | v, w, o => H.say (.app v w) o
def unH : Un → Val A → Val A → Prop
  | .car, .pair x _, o => o = x
  | .cdr, .pair _ y, o => o = y
  | .pairp, .pair _ _, o => o = truth true
  | .pairp, .atom _, o => o = truth false
  | u, v, o => H.say (.un u v) o
def binH : Bin → Val A → Val A → Val A → Prop
  | .cons, v, w, o => o = .pair v w
  | .eq, .atom a, .atom b, o => o = truth (decide (a = b))
  | .eq, v, w, o => H.say (.eq v w) o
def he (ap : Env A → Prog A → Val A → Prop) (ρ : Env A) : Prog A → Val A → Prop
  | .quote d, o => o = d.toVal
  | .var n, o => match ρ.get n with | .val v => o = v | .err _ => H.say (.var n ρ) o
  | .lam b, o => o = .fn b ρ
  | .app f x, o => ∃ g, he ap ρ f g ∧ ∃ w, he ap ρ x w ∧ enterH H ap g w o
  | .ite c t e, o => ∃ v, he ap ρ c v ∧
      ((v = .atom Truth.tt ∧ he ap ρ t o) ∨ (v = .atom Truth.ff ∧ he ap ρ e o) ∨
       (v ≠ .atom Truth.tt ∧ v ≠ .atom Truth.ff ∧
        ((H.pick v true ∧ he ap ρ t o) ∨ (H.pick v false ∧ he ap ρ e o) ∨ H.say (.ite v) o)))
  | .un u a, o => ∃ v, he ap ρ a v ∧ unH H u v o
  | .bin b x y, o => ∃ v, he ap ρ x v ∧ ∃ w, he ap ρ y w ∧ binH H b v w o
/-- With at most `n` functions entered one inside the other. -/
def HE : Nat → Env A → Prog A → Val A → Prop
  | 0 => fun _ _ _ => False
  | n+1 => he H (HE n)
/-- **What a program gives on a machine.** -/
def Gives (p : Prog A) (o : Val A) : Prop := ∃ n, HE H n .nil p o
end

/-! ## Programs and values written out -/
def mkD (m : Mk) : Data A := .atom (Marks.mark m)
def mkV (m : Mk) : Val A := .atom (Marks.mark m)
def repD : Data A → Data A
  | .atom a => .pair (mkD .atom) (.atom a)
  | .pair x y => .pair (mkD .pair) (.pair (repD x) (repD y))
/-- As `rep`, but constants are written with their marks. -/
def repX : Prog A → Data A
  | .quote d => .pair (nm .quote) (repD d)
  | .var n => repVar n
  | .lam b => .pair (nm .lam) (repX b)
  | .app f x => .pair (nm .app) (.pair (repX f) (repX x))
  | .ite c t e => .pair (nm .ite) (.pair (repX c) (.pair (repX t) (repX e)))
  | .un o a => .pair (nm o.form) (repX a)
  | .bin o a b => .pair (nm o.form) (.pair (repX a) (repX b))
mutual
def repV : Val A → Val A
  | .atom a => .pair (mkV .atom) (.atom a)
  | .pair x y => .pair (mkV .pair) (.pair (repV x) (repV y))
  | .fn b ρ => .pair (mkV .fn) (.pair (repX b).toVal (repE ρ))
def repE : Env A → Val A
  | .nil => .atom Truth.ff
  | .cons v ρ => .pair (repV v) (repE ρ)
end
def badV (m : Mk) (v : Val A) : Val A := .pair (mkV .err) (.pair (mkV m) v)
def repErr : Err A → Val A
  | .unbound => badV .unbound (.atom Truth.ff)
  | .notFn v => badV .notFn (repV v)
  | .notPair v => badV .notPair (repV v)
  | .notAtom v => badV .notAtom (repV v)
  | .notTruth v => badV .notTruth (repV v)
def repR : Res A → Val A | .val v => repV v | .err e => repErr e
theorem repD_eq : ∀ d : Data A, (repD d).toVal = repV d.toVal
  | .atom _ => rfl
  | .pair x y => by simp [repD, repV, Data.toVal, mkD, mkV, repD_eq x, repD_eq y]

/-! ## The interpreter
Variables: 0 what to do with the answer, 1 the program's variables, 2 the program, 3 the
interpreter itself. An answer is never given back to be looked at: it is passed on, and an
error is given by not passing anything on. -/
def onto (s p e k : Prog A) : Prog A := .app (.app (.app (.app s s) p) e) k
def isX (f : Form) (c d : Prog A) : Prog A :=
  .ite (.bin .eq (.un .car (.var 2)) (.quote (nm f))) c d
def isM (v : Prog A) (m : Mk) (c d : Prog A) : Prog A :=
  .ite (.bin .eq (.un .car v) (.quote (mkD m))) c d
def isA (v : Prog A) (a : A) (c d : Prog A) : Prog A :=
  .ite (.bin .eq (.un .cdr v) (.quote (.atom a))) c d
def badP (m : Mk) (v : Prog A) : Prog A := .bin .cons (.quote (mkD .err)) (.bin .cons (.quote (mkD m)) v)
def yesD : Data A := repD (.atom Truth.tt)
def noD : Data A := repD (.atom Truth.ff)
def cAppX : Prog A :=   -- 0 operand, 1 operator, 2 what to do next
  isM (.var 1) .fn
    (onto (.var 5) (.un .car (.un .cdr (.var 1))) (.bin .cons (.var 0) (.un .cdr (.un .cdr (.var 1)))) (.var 2))
    (badP .notFn (.var 1))
def cApp : Prog A := onto (.var 4) (.un .cdr (.un .cdr (.var 3))) (.var 2) (.lam cAppX)
def cIte : Prog A :=
  let two := Prog.un (A := A) .cdr (.un .cdr (.var 3))
  isM (.var 0) .atom
    (isA (.var 0) Truth.tt (onto (.var 4) (.un .car two) (.var 2) (.var 1))
      (isA (.var 0) Truth.ff (onto (.var 4) (.un .cdr two) (.var 2) (.var 1))
        (badP .notTruth (.var 0))))
    (badP .notTruth (.var 0))
def cCar : Prog A :=
  isM (.var 0) .pair (.app (.var 1) (.un .car (.un .cdr (.var 0)))) (badP .notPair (.var 0))
def cCdr : Prog A :=
  isM (.var 0) .pair (.app (.var 1) (.un .cdr (.un .cdr (.var 0)))) (badP .notPair (.var 0))
def cPairp : Prog A :=
  isM (.var 0) .pair (.app (.var 1) (.quote yesD)) (.app (.var 1) (.quote noD))
def cConsX : Prog A :=
  .app (.var 2) (.bin .cons (.quote (mkD .pair)) (.bin .cons (.var 1) (.var 0)))
def cCons : Prog A := onto (.var 4) (.un .cdr (.un .cdr (.var 3))) (.var 2) (.lam cConsX)
def cEqX : Prog A :=
  isM (.var 1) .atom
    (isM (.var 0) .atom
      (.ite (.bin .eq (.un .cdr (.var 1)) (.un .cdr (.var 0)))
        (.app (.var 2) (.quote yesD)) (.app (.var 2) (.quote noD)))
      (badP .notAtom (.var 0)))
    (badP .notAtom (.var 1))
def cEq : Prog A := onto (.var 4) (.un .cdr (.un .cdr (.var 3))) (.var 2) (.lam cEqX)
def bodyX : Prog A :=
  let r : Prog A := .un .cdr (.var 2)
  let sub (p k : Prog A) : Prog A := onto (.var 3) p (.var 1) (.lam k)
  let none' : Prog A := badP .unbound falseP
  isX .quote (.app (.var 0) r) <|
  isX .here (.ite (.un .pairp (.var 1)) (.app (.var 0) (.un .car (.var 1))) none') <|
  isX .out (.ite (.un .pairp (.var 1)) (onto (.var 3) r (.un .cdr (.var 1)) (.var 0)) none') <|
  isX .lam (.app (.var 0) (.bin .cons (.quote (mkD .fn)) (.bin .cons r (.var 1)))) <|
  isX .app (sub (.un .car r) cApp) <|
  isX .ite (sub (.un .car r) cIte) <|
  isX .car (sub r cCar) <|
  isX .cdr (sub r cCdr) <|
  isX .pairp (sub r cPairp) <|
  isX .cons (sub (.un .car r) cCons) <|
  sub (.un .car r) cEq
def selfX : Prog A := .lam (.lam (.lam (.lam bodyX)))
/-- `p`, interpreted with nothing left to the machine underneath. -/
def explicit (p : Prog A) : Prog A := onto selfX (.quote (repX p)) falseP (.lam (.var 0))

/-! ## Each part, as an equation, on any machine -/
section
variable {H : Host A}
def selfXV : Val A := .fn (.lam (.lam (.lam bodyX))) .nil
def at4 (k u : Val A) (d : Data A) : Env A := .cons k (.cons u (.cons d.toVal (.cons selfXV .nil)))
variable (H) in
/-- Interpreting `d`, with variables `u`, then doing `k`, comes to `o`. -/
def X (n : Nat) (d : Data A) (u k o : Val A) : Prop := HE H n (at4 k u d) bodyX o
variable (H) in
def EN (n : Nat) (k w o : Val A) : Prop := enterH H (HE H n) k w o

variable {n : Nat} {ρ : Env A} {u k o v w : Val A} {d x y z : Data A}
theorem onto_eq {s p e c : Prog A} (hs : ∀ o, he H (HE H n) ρ s o ↔ o = selfXV)
    (hp : ∀ o, he H (HE H n) ρ p o ↔ o = d.toVal) (hu : ∀ o, he H (HE H n) ρ e o ↔ o = u)
    (hk : ∀ o, he H (HE H n) ρ c o ↔ o = k) :
    he H (HE H n) ρ (onto s p e c) o ↔ X H n d u k o := by
  simp only [onto, he, hs, hp, hu, hk, exists_eq_left]
  cases n with
  | zero => simp [enterH, selfXV, HE, X]
  | succ n =>
    simp only [enterH, selfXV, HE, he, exists_eq_left]
    rfl
theorem isX_eq {f g : Form} {c e : Prog A} :
    he H (HE H n) (at4 k u (.pair (nm g) x)) (isX f c e) o ↔
      if g = f then he H (HE H n) (at4 k u (.pair (nm g) x)) c o
      else he H (HE H n) (at4 k u (.pair (nm g) x)) e o := by
  by_cases h : g = f <;>
    simp [isX, he, at4, Env.get, Data.toVal, nm, unH, binH, truth, h, Truth.ne, (Truth.ne (A := A)).symm]
theorem isM_eq {m m' : Mk} {p c e : Prog A} (hp : ∀ o, he H (HE H n) ρ p o ↔ o = .pair (mkV m') v) :
    he H (HE H n) ρ (isM p m c e) o ↔ if m' = m then he H (HE H n) ρ c o else he H (HE H n) ρ e o := by
  by_cases h : m' = m <;>
    simp [isM, he, hp, unH, binH, mkV, mkD, Data.toVal, truth, h, Truth.ne, (Truth.ne (A := A)).symm]
theorem isA_eq {a b : A} {p c e : Prog A} (hp : ∀ o, he H (HE H n) ρ p o ↔ o = .pair v (.atom b)) :
    he H (HE H n) ρ (isA p a c e) o ↔ if b = a then he H (HE H n) ρ c o else he H (HE H n) ρ e o := by
  by_cases h : b = a <;>
    simp [isA, he, hp, unH, binH, Data.toVal, truth, h, Truth.ne, (Truth.ne (A := A)).symm]
theorem badP_eq {m : Mk} {p : Prog A} (hp : ∀ o, he H (HE H n) ρ p o ↔ o = v) :
    he H (HE H n) ρ (badP m p) o ↔ o = badV m v := by
  simp [badP, he, hp, binH, badV, mkV, mkD, Data.toVal]

/-- Open `bodyX` at the part for the form in hand. -/
macro "at_form" : tactic => `(tactic|
  simp only [X, HE, bodyX, isX_eq, if_true, reduceCtorEq, if_false])
macro "look" : tactic => `(tactic| (intro o; simp [he, at4, Env.get, Data.toVal, unH, binH]))

theorem x_quote : X H (n+1) (.pair (nm .quote) d) u k o ↔ EN H n k d.toVal o := by
  at_form; simp [he, at4, Env.get, Data.toVal, unH, EN]
theorem x_here : X H (n+1) (.pair (nm .here) x) (.pair v w) k o ↔ EN H n k v o := by
  at_form; simp [he, at4, Env.get, unH, EN, truth, Truth.ne]
theorem x_here0 {a : A} : X H (n+1) (.pair (nm .here) x) (.atom a) k o ↔ o = repErr .unbound := by
  at_form; simp [he, at4, Env.get, unH, binH, badP, truth, (Truth.ne (A := A)).symm, repErr, badV, mkV, mkD,
    falseP, Data.toVal]
theorem x_out : X H (n+1) (.pair (nm .out) d) (.pair v w) k o ↔ X H n d w k o := by
  rw [← onto_eq (n := n) (d := d) (u := w) (ρ := at4 k (.pair v w) (.pair (nm .out) d)) (s := .var 3)
    (p := .un .cdr (.var 2)) (e := .un .cdr (.var 1)) (c := .var 0) (by look) (by look) (by look) (by look)]
  at_form; simp [he, at4, Env.get, unH, truth, Truth.ne]
theorem x_out0 {a : A} : X H (n+1) (.pair (nm .out) x) (.atom a) k o ↔ o = repErr .unbound := by
  at_form; simp [he, at4, Env.get, unH, binH, badP, truth, (Truth.ne (A := A)).symm, repErr, badV, mkV, mkD,
    falseP, Data.toVal]
theorem x_lam : X H (n+1) (.pair (nm .lam) d) u k o ↔
    EN H n k (.pair (mkV .fn) (.pair d.toVal u)) o := by
  at_form; simp [he, at4, Env.get, Data.toVal, unH, binH, EN, mkD, mkV]

/-- What is done with the answer of a part: `c`, remembering where it was asked. -/
def later (c : Prog A) (k u : Val A) (d : Data A) : Val A := .fn c (at4 k u d)
theorem x_app : X H (n+1) (.pair (nm .app) (.pair x y)) u k o ↔
    X H n x u (later cApp k u (.pair (nm .app) (.pair x y))) o := by
  at_form; exact onto_eq (by look) (by look) (by look) (by look; rfl)
theorem x_ite : X H (n+1) (.pair (nm .ite) (.pair x y)) u k o ↔
    X H n x u (later cIte k u (.pair (nm .ite) (.pair x y))) o := by
  at_form; exact onto_eq (by look) (by look) (by look) (by look; rfl)
def Un.next : Un → Prog A | .car => cCar | .cdr => cCdr | .pairp => cPairp
def Bin.next : Bin → Prog A | .cons => cCons | .eq => cEq
def Bin.nextX : Bin → Prog A | .cons => cConsX | .eq => cEqX
theorem x_un {q : Un} : X H (n+1) (.pair (nm q.form) d) u k o ↔
    X H n d u (later q.next k u (.pair (nm q.form) d)) o := by
  cases q <;> simp only [Un.form, Un.next] <;> at_form <;>
    exact onto_eq (by look) (by look) (by look) (by look; rfl)
theorem x_bin {q : Bin} : X H (n+1) (.pair (nm q.form) (.pair x y)) u k o ↔
    X H n x u (later q.next k u (.pair (nm q.form) (.pair x y))) o := by
  cases q <;> simp only [Bin.form, Bin.next] <;> at_form <;>
    exact onto_eq (by look) (by look) (by look) (by look; rfl)

/-- After the operator: the operand. After the first of two: the second. -/
def later2 (c : Prog A) (v k u : Val A) (d : Data A) : Val A := .fn c (.cons v (at4 k u d))
theorem k_app : EN H (n+1) (later cApp k u (.pair z (.pair x y))) v o ↔
    X H n y u (later2 cAppX v k u (.pair z (.pair x y))) o :=
  onto_eq (by look) (by look) (by look) (by look; rfl)
theorem k_bin {q : Bin} : EN H (n+1) (later q.next k u (.pair z (.pair x y))) v o ↔
    X H n y u (later2 q.nextX v k u (.pair z (.pair x y))) o := by
  cases q <;> exact onto_eq (by look) (by look) (by look) (by look; rfl)
theorem k_app_fn {b : Prog A} {σ : Env A} {z : Data A} :
    EN H (n+1) (later2 cAppX (repV (.fn b σ)) k u z) w o ↔ X H n (repX b) (.pair w (repE σ)) k o := by
  refine (isM_eq (m' := .fn) (v := .pair (repX b).toVal (repE σ)) (by look; simp [repV])).trans ?_
  rw [if_pos rfl]
  exact onto_eq (by look) (by look; simp [repV, unH]) (by look; simp [repV, unH, binH]) (by look)
theorem k_app_no {f : Val A} {z : Data A} (h : ∀ b σ, f ≠ .fn b σ) :
    EN H (n+1) (later2 cAppX (repV f) k u z) w o ↔ o = repErr (.notFn f) := by
  cases f with
  | fn b σ => exact absurd rfl (h b σ)
  | atom a =>
    refine (isM_eq (m' := .atom) (v := .atom a) (by look; simp [repV])).trans ?_
    simp only [reduceCtorEq, if_false]; exact badP_eq (by look)
  | pair a b =>
    refine (isM_eq (m' := .pair) (v := .pair (repV a) (repV b)) (by look; simp [repV])).trans ?_
    simp only [reduceCtorEq, if_false]; exact badP_eq (by look)
theorem k_ite_yes : EN H (n+1) (later cIte k u (.pair z (.pair x (.pair y d)))) (repV (.atom Truth.tt)) o ↔
    X H n y u k o := by
  refine (isM_eq (m' := .atom) (v := .atom Truth.tt) (by look; simp [repV])).trans ?_
  rw [if_pos rfl]
  refine (isA_eq (v := mkV .atom) (b := Truth.tt) (by look; simp [repV])).trans ?_
  rw [if_pos rfl]; exact onto_eq (by look) (by look) (by look) (by look)
theorem k_ite_no : EN H (n+1) (later cIte k u (.pair z (.pair x (.pair y d)))) (repV (.atom Truth.ff)) o ↔
    X H n d u k o := by
  refine (isM_eq (m' := .atom) (v := .atom Truth.ff) (by look; simp [repV])).trans ?_
  rw [if_pos rfl]
  refine (isA_eq (v := mkV .atom) (b := Truth.ff) (by look; simp [repV])).trans ?_
  rw [if_neg (Truth.ne (A := A)).symm]
  refine (isA_eq (v := mkV .atom) (b := Truth.ff) (by look; simp [repV])).trans ?_
  rw [if_pos rfl]; exact onto_eq (by look) (by look) (by look) (by look)
theorem k_ite_bad {c : Val A} (h : c ≠ .atom Truth.tt) (h' : c ≠ .atom Truth.ff) :
    EN H (n+1) (later cIte k u z) (repV c) o ↔ o = repErr (.notTruth c) := by
  cases c with
  | atom a =>
    refine (isM_eq (m' := .atom) (v := .atom a) (by look; simp [repV])).trans ?_
    rw [if_pos rfl]
    refine (isA_eq (v := mkV .atom) (b := a) (by look; simp [repV])).trans ?_
    rw [if_neg (fun k => h (by rw [k]))]
    refine (isA_eq (v := mkV .atom) (b := a) (by look; simp [repV])).trans ?_
    rw [if_neg (fun k => h' (by rw [k]))]; exact badP_eq (by look)
  | pair a b =>
    refine (isM_eq (m' := .pair) (v := .pair (repV a) (repV b)) (by look; simp [repV])).trans ?_
    simp only [reduceCtorEq, if_false]; exact badP_eq (by look)
  | fn b σ =>
    refine (isM_eq (m' := .fn) (v := .pair (repX b).toVal (repE σ)) (by look; simp [repV])).trans ?_
    simp only [reduceCtorEq, if_false]; exact badP_eq (by look)

variable (H) in
/-- A result handed on: a value goes to `k`, an error is the answer. -/
def pass (n : Nat) (k : Val A) (r : Res A) (o : Val A) : Prop :=
  match r with | .val v => EN H n k (repV v) o | .err e => o = repErr e
theorem k_un {q : Un} {a : Val A} : EN H (n+1) (later q.next k u z) (repV a) o ↔ pass H n k (q.on a) o := by
  cases a with
  | atom a =>
    cases q <;>
    · refine (isM_eq (m' := .atom) (v := .atom a) (by look; simp [repV])).trans ?_
      simp only [reduceCtorEq, if_false]
      first
      | exact badP_eq (by look)
      | simp [he, at4, Env.get, pass, Un.on, truth, EN, noD, repD_eq, Data.toVal]
  | pair a b =>
    cases q <;>
    · refine (isM_eq (m' := .pair) (v := .pair (repV a) (repV b)) (by look; simp [repV])).trans ?_
      simp [he, at4, Env.get, pass, Un.on, truth, EN, yesD, repD_eq, Data.toVal, repV, unH]
  | fn b σ =>
    cases q <;>
    · refine (isM_eq (m' := .fn) (v := .pair (repX b).toVal (repE σ)) (by look; simp [repV])).trans ?_
      simp only [reduceCtorEq, if_false]
      first
      | exact badP_eq (by look)
      | simp [he, at4, Env.get, pass, Un.on, truth, EN, noD, repD_eq, Data.toVal]
theorem repV_mark : ∀ a : Val A, ∃ m x, repV a = .pair (mkV m) x ∧ (m = .atom ↔ ∃ b, a = .atom b)
  | .atom a => ⟨.atom, _, rfl, by simp⟩
  | .pair _ _ => ⟨.pair, _, rfl, by simp⟩
  | .fn _ _ => ⟨.fn, _, rfl, by simp⟩
theorem k_binX {q : Bin} {a b : Val A} :
    EN H (n+1) (later2 q.nextX (repV a) k u z) (repV b) o ↔ pass H n k (q.on a b) o := by
  cases q with
  | cons => simp [EN, later2, enterH, HE, Bin.nextX, cConsX, he, at4, Env.get, binH, pass, Bin.on, repV,
      mkD, mkV, Data.toVal]
  | eq =>
    obtain ⟨m, s, hm, hm'⟩ := repV_mark a
    obtain ⟨m2, s2, hm2, hm2'⟩ := repV_mark b
    refine (isM_eq (m' := m) (v := s) (by look; simp [hm])).trans ?_
    by_cases h : m = .atom
    · obtain ⟨a, rfl⟩ := hm'.1 h
      rw [if_pos h]
      refine (isM_eq (m' := m2) (v := s2) (by look; simp [hm2])).trans ?_
      by_cases h2 : m2 = .atom
      · obtain ⟨b, rfl⟩ := hm2'.1 h2
        rw [if_pos h2]
        by_cases e : a = b <;>
          simp [he, at4, Env.get, pass, Bin.on, truth, EN, yesD, noD, repD_eq, Data.toVal, repV, unH, binH, e,
            Truth.ne, (Truth.ne (A := A)).symm]
      · rw [if_neg h2]
        have : ∀ c, b ≠ .atom c := fun c k => h2 (hm2'.2 ⟨c, k⟩)
        refine (badP_eq (v := repV b) (by look)).trans ?_
        cases b with
        | atom c => exact absurd rfl (this c)
        | _ => rfl
    · rw [if_neg h]
      have : ∀ c, a ≠ .atom c := fun c k => h (hm'.2 ⟨c, k⟩)
      refine (badP_eq (v := repV a) (by look)).trans ?_
      cases a with
      | atom c => exact absurd rfl (this c)
      | _ => rfl

/-! ## It is right, on every machine -/
/-- What a variable gives. -/
theorem x_var : ∀ (i : Nat) (ρ : Env A) (n : Nat), X H n (repVar i) (repE ρ) k o →
    ∃ m < n, pass H m k (ρ.get i) o
  | _, _, 0, h => h.elim
  | 0, .nil, n+1, h => ⟨n, by omega, x_here0.1 h⟩
  | 0, .cons _ _, n+1, h => ⟨n, by omega, x_here.1 h⟩
  | _+1, .nil, n+1, h => ⟨n, by omega, x_out0.1 h⟩
  | i+1, .cons _ ρ, n+1, h => by
    obtain ⟨m, hm, q⟩ := x_var i ρ n (x_out.1 h); exact ⟨m, by omega, q⟩
theorem var_x : ∀ (i : Nat) (ρ : Env A) (m : Nat), pass H m k (ρ.get i) o →
    ∃ n, X H n (repVar i) (repE ρ) k o
  | 0, .nil, m, h => ⟨m+1, x_here0.2 h⟩
  | 0, .cons _ _, m, h => ⟨m+1, x_here.2 h⟩
  | _+1, .nil, m, h => ⟨m+1, x_out0.2 h⟩
  | i+1, .cons _ ρ, m, h => by obtain ⟨n, q⟩ := var_x i ρ m h; exact ⟨n+1, x_out.2 q⟩

theorem anyk {m : Nat} {e : Err A} (q : pass H m k (.err e) o) (k' : Val A) : pass H m k' (.err e) o := q
/-- Whatever the program gives, `explicit` hands on. -/
theorem x_complete {ρ : Env A} {p : Prog A} {r : Res A} (h : Ev ρ p r) :
    ∀ k o m, pass H m k r o → ∃ n, X H n (repX p) (repE ρ) k o := by
  induction h with
  | quote => exact fun k o m q => ⟨m+1, x_quote.2 (by rw [repD_eq]; exact q)⟩
  | @var ρ i => exact fun k o m q => var_x i ρ m q
  | lam => exact fun k o m q => ⟨m+1, x_lam.2 q⟩
  | app _ _ _ i1 i2 i3 =>
    intro k o m q
    obtain ⟨a, h3⟩ := i3 k o m q
    obtain ⟨b, h2⟩ := i2 _ o (a+1) (k_app_fn.2 h3)
    obtain ⟨c, h1⟩ := i1 _ o (b+1) (k_app.2 h2)
    exact ⟨c+1, x_app.2 h1⟩
  | app_e1 _ i1 =>
    intro k o m q
    exact Exists.elim (i1 _ o m (anyk q _)) fun c h1 => ⟨c+1, x_app.2 h1⟩
  | app_e2 _ _ i1 i2 =>
    intro k o m q
    exact Exists.elim (i2 _ o m (anyk q _)) fun b h2 =>
      Exists.elim (i1 _ o (b+1) (k_app.2 h2)) fun c h1 => ⟨c+1, x_app.2 h1⟩
  | app_no _ _ hv i1 i2 =>
    intro k o m q
    obtain ⟨b, h2⟩ := i2 _ o (m+1) ((k_app_no hv).2 q)
    obtain ⟨c, h1⟩ := i1 _ o (b+1) (k_app.2 h2)
    exact ⟨c+1, x_app.2 h1⟩
  | ite_e _ i1 =>
    intro k o m q
    exact Exists.elim (i1 _ o m (anyk q _)) fun c h1 => ⟨c+1, x_ite.2 h1⟩
  | ite_no _ _ i1 i2 =>
    intro k o m q
    obtain ⟨b, h2⟩ := i2 k o m q
    obtain ⟨c, h1⟩ := i1 _ o (b+1) (k_ite_no.2 h2)
    exact ⟨c+1, x_ite.2 h1⟩
  | ite_yes _ _ i1 i2 =>
    intro k o m q
    obtain ⟨b, h2⟩ := i2 k o m q
    obtain ⟨c, h1⟩ := i1 _ o (b+1) (k_ite_yes.2 h2)
    exact ⟨c+1, x_ite.2 h1⟩
  | ite_bad _ h h' i1 =>
    intro k o m q
    obtain ⟨c, h1⟩ := i1 _ o (m+1) ((k_ite_bad h h').2 q)
    exact ⟨c+1, x_ite.2 h1⟩
  | un _ i1 => intro k o m q; obtain ⟨c, h1⟩ := i1 _ o (m+1) (k_un.2 q); exact ⟨c+1, x_un.2 h1⟩
  | un_e _ i1 =>
    intro k o m q
    exact Exists.elim (i1 _ o m (anyk q _)) fun c h1 => ⟨c+1, x_un.2 h1⟩
  | bin _ _ i1 i2 =>
    intro k o m q
    obtain ⟨b, h2⟩ := i2 _ o (m+1) (k_binX.2 q)
    obtain ⟨c, h1⟩ := i1 _ o (b+1) (k_bin.2 h2)
    exact ⟨c+1, x_bin.2 h1⟩
  | bin_e1 _ i1 =>
    intro k o m q
    exact Exists.elim (i1 _ o m (anyk q _)) fun c h1 => ⟨c+1, x_bin.2 h1⟩
  | bin_e2 _ _ i1 i2 =>
    intro k o m q
    exact Exists.elim (i2 _ o m (anyk q _)) fun b h2 =>
      Exists.elim (i1 _ o (b+1) (k_bin.2 h2)) fun c h1 => ⟨c+1, x_bin.2 h1⟩

/-- Whatever `explicit` comes to, it had from a result of the program. -/
theorem x_sound : ∀ (n : Nat) (p : Prog A) (ρ : Env A) (k o : Val A),
    X H n (repX p) (repE ρ) k o → ∃ r, Ev ρ p r ∧ ∃ m < n, pass H m k r o := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p ρ k o h
  cases n with
  | zero => exact h.elim
  | succ n =>
  cases p with
  | quote d => exact ⟨_, .quote, n, by omega, by have := x_quote.1 h; rwa [repD_eq] at this⟩
  | var i => exact ⟨_, .var, x_var i ρ _ h⟩
  | lam b => exact ⟨_, .lam, n, by omega, x_lam.1 h⟩
  | app f x =>
    obtain ⟨r, h1, m, hm, q⟩ := ih n (by omega) f ρ _ o (x_app.1 h)
    cases r with
    | err e => exact ⟨_, .app_e1 h1, m, by omega, q⟩
    | val g =>
    cases m with
    | zero => exact (show False from q).elim
    | succ m =>
    obtain ⟨r, h2, l, hl, q⟩ := ih m (by omega) x ρ _ o (k_app.1 q)
    cases r with
    | err e => exact ⟨_, .app_e2 h1 h2, l, by omega, q⟩
    | val w =>
    cases l with
    | zero => exact (show False from q).elim
    | succ l =>
    cases g with
    | fn b σ =>
      obtain ⟨r, h3, j, hj, q⟩ := ih l (by omega) b (.cons w σ) k o (k_app_fn.1 q)
      exact ⟨r, .app h1 h2 h3, j, by omega, q⟩
    | atom a => exact ⟨_, .app_no h1 h2 (by simp), l, by omega, (k_app_no (by simp)).1 q⟩
    | pair a b => exact ⟨_, .app_no h1 h2 (by simp), l, by omega, (k_app_no (by simp)).1 q⟩
  | ite c t e =>
    obtain ⟨r, h1, m, hm, q⟩ := ih n (by omega) c ρ _ o (x_ite.1 h)
    cases r with
    | err e => exact ⟨_, .ite_e h1, m, by omega, q⟩
    | val g =>
    cases m with
    | zero => exact (show False from q).elim
    | succ m =>
    by_cases a : g = .atom Truth.tt
    · subst a
      obtain ⟨r, h2, l, hl, q⟩ := ih m (by omega) t ρ k o (k_ite_yes.1 q)
      exact ⟨r, .ite_yes h1 h2, l, by omega, q⟩
    by_cases b : g = .atom Truth.ff
    · subst b
      obtain ⟨r, h2, l, hl, q⟩ := ih m (by omega) e ρ k o (k_ite_no.1 q)
      exact ⟨r, .ite_no h1 h2, l, by omega, q⟩
    · exact ⟨_, .ite_bad h1 a b, m, by omega, (k_ite_bad a b).1 q⟩
  | un u a =>
    obtain ⟨r, h1, m, hm, q⟩ := ih n (by omega) a ρ _ o (x_un.1 h)
    cases r with
    | err e => exact ⟨_, .un_e h1, m, by omega, q⟩
    | val g =>
    cases m with
    | zero => cases u <;> exact (show False from q).elim
    | succ m => exact ⟨_, .un h1, m, by omega, k_un.1 q⟩
  | bin u a b =>
    obtain ⟨r, h1, m, hm, q⟩ := ih n (by omega) a ρ _ o (x_bin.1 h)
    cases r with
    | err e => exact ⟨_, .bin_e1 h1, m, by omega, q⟩
    | val g =>
    cases m with
    | zero => cases u <;> exact (show False from q).elim
    | succ m =>
    obtain ⟨r, h2, l, hl, q⟩ := ih m (by omega) b ρ _ o (k_bin.1 q)
    cases r with
    | err e => exact ⟨_, .bin_e2 h1 h2, l, by omega, q⟩
    | val w =>
    cases l with
    | zero => cases u <;> exact (show False from q).elim
    | succ l => exact ⟨_, .bin h1 h2, l, by omega, k_binX.1 q⟩

theorem explicit_x {p : Prog A} : HE H (n+1) .nil (explicit p) o ↔
    X H n (repX p) (.atom Truth.ff) (.fn (.var 0) .nil) o :=
  onto_eq (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
/-- The last thing done with an answer is to give it. -/
theorem pass_last {r : Res A} : pass H (n+1) (.fn (.var 0) .nil) r o ↔ o = repR r := by
  cases r <;> simp [pass, repR, EN, enterH, HE, he, Env.get]
end

/-- **On every machine, `explicit` interprets our language.** It gives exactly the results
of the program in our language, with errors written out, and nothing else. -/
theorem explicit_anywhere (H : Host A) (p : Prog A) (o : Val A) :
    Gives H (explicit p) o ↔ ∃ r, Ev .nil p r ∧ o = repR r := by
  constructor
  · rintro ⟨n, h⟩
    cases n with
    | zero => exact h.elim
    | succ n =>
      obtain ⟨r, hr, m, _, q⟩ := x_sound n p .nil _ o (explicit_x.1 h)
      refine ⟨r, hr, ?_⟩
      cases m with
      | zero => cases r with
        | val v => exact (show False from q).elim
        | err e => exact q
      | succ m => exact pass_last.1 q
  · rintro ⟨r, hr, h⟩
    obtain ⟨n, q⟩ := x_complete (H := H) hr (.fn (.var 0) .nil) o 1 (pass_last.2 h)
    exact ⟨n+1, explicit_x.2 q⟩

/-! ## So it settles the language -/
theorem repV_data : ∀ {d : Data A} {v : Val A}, repV d.toVal = repV v → v = d.toVal := by
  intro d
  induction d with
  | atom a => intro v h; cases v <;> simp [repV, Data.toVal, mkV] at h ⊢; exact h.symm
  | pair x y ix iy =>
    intro v h
    cases v with
    | pair a b => simp only [repV, Data.toVal, Val.pair.injEq, true_and] at h ⊢; exact ⟨ix h.1, iy h.2⟩
    | _ => simp [repV, Data.toVal, mkV] at h
theorem repV_err {v : Val A} {e : Err A} : repV v ≠ repErr e := by
  cases v <;> cases e <;> simp [repV, repErr, badV, mkV]

/-- **`explicit` is right about the machine it runs on**: for every program and every value
made of atoms and pairs, the program has that value there exactly when `explicit`, run
there, answers with it. -/
def Fits (H : Host A) : Prop :=
  ∀ (p : Prog A) (d : Data A), Gives H p d.toVal ↔ Gives H (explicit p) (repV d.toVal)
/-- **Then its language is ours.** -/
theorem explicit_settles {H : Host A} (h : Fits H) (p : Prog A) (d : Data A) :
    Gives H p d.toVal ↔ Ev .nil p (.val d.toVal) := by
  rw [h p d, explicit_anywhere]
  constructor
  · rintro ⟨r, hr, e⟩
    cases r with
    | val v => rwa [repV_data e] at hr
    | err e' => exact absurd e repV_err
  · exact fun hr => ⟨_, hr, rfl⟩
/-- And the other way: on a machine with our language it is right. -/
theorem fits_iff {H : Host A} :
    Fits H ↔ ∀ (p : Prog A) (d : Data A), Gives H p d.toVal ↔ Ev .nil p (.val d.toVal) := by
  refine ⟨fun h p d => explicit_settles h p d, fun h p d => ?_⟩
  rw [h p d, explicit_anywhere]
  constructor
  · exact fun hr => ⟨_, hr, rfl⟩
  · rintro ⟨r, hr, e⟩
    cases r with
    | val v => rwa [repV_data e] at hr
    | err e' => exact absurd e repV_err

/-! ## Ours is a machine, and Scheme's `if` is found out -/
/-- Nothing where we report an error; `pair?` of a function is false. -/
def ours : Host A where
  say | .un .pairp _, o => o = truth false | _, _ => False
  pick _ _ := False
theorem ours_calc : ∀ n (ρ : Env A) p v, HE ours n ρ p v ↔ calc' n ρ p = some (.val v) := by
  intro n
  induction n with
  | zero => intro ρ p v; simp [HE, calc']
  | succ n ih =>
    intro ρ p
    induction p with
    | quote d => intro v; simp [HE, he, calc', ev1, eq_comm]
    | var i =>
      intro v; simp only [HE, he, calc', ev1]
      cases h : ρ.get i <;> simp [ours, eq_comm]
    | lam b => intro v; simp [HE, he, calc', ev1, eq_comm]
    | app f x i1 i2 =>
      intro v
      simp only [HE, calc'] at i1 i2
      simp only [HE, he, calc', ev1, i1, i2, andThen_some, reduceCtorEq, and_false, exists_false, false_or]
      refine exists_congr fun g => and_congr_right fun _ => exists_congr fun w => and_congr_right fun _ => ?_
      cases g with
      | fn b σ => exact ih _ _ _
      | _ => simp [enterH, enter, ours]
    | ite c t e i1 i2 i3 =>
      intro v
      simp only [HE, calc'] at i1 i2 i3
      simp only [HE, he, calc', ev1, i1, i2, i3, andThen_some, reduceCtorEq, and_false, exists_false, false_or]
      refine exists_congr fun g => and_congr_right fun _ => ?_
      by_cases a : g = .atom Truth.tt
      · subst a; simp [Truth.ne]
      by_cases b : g = .atom Truth.ff
      · subst b; simp [(Truth.ne (A := A)).symm]
      · simp [a, b, choose_bad a b, ours]
    | un o a i1 =>
      intro v
      simp only [HE, calc'] at i1
      simp only [HE, he, calc', ev1, i1, andThen_some, reduceCtorEq, and_false, exists_false, false_or]
      refine exists_congr fun g => and_congr_right fun _ => ?_
      cases o <;> cases g <;> simp [unH, Un.on, ours, eq_comm]
    | bin o a b i1 i2 =>
      intro v
      simp only [HE, calc'] at i1 i2
      simp only [HE, he, calc', ev1, i1, i2, andThen_some, reduceCtorEq, and_false, exists_false, false_or]
      refine exists_congr fun g => and_congr_right fun _ => exists_congr fun w => and_congr_right fun _ => ?_
      cases o <;> cases g <;> cases w <;> simp [binH, Bin.on, ours, eq_comm]
theorem ours_is (p : Prog A) (v : Val A) : Gives ours p v ↔ Ev .nil p (.val v) :=
  ⟨fun ⟨n, h⟩ => calc_sound n _ _ _ ((ours_calc n _ _ _).1 h),
   fun h => let ⟨n, k⟩ := h.calc; ⟨n, (ours_calc n _ _ _).2 k⟩⟩
theorem ours_fits : Fits (ours : Host A) := fits_iff.2 fun p d => ours_is p d.toVal

/-- A machine whose `if` may take the first branch on some pair is found out. -/
theorem loose_if_found (H : Host A) (d d' : Data A) (h : H.pick (Data.pair d d').toVal true) : ¬ Fits H := by
  intro f
  let p : Prog A := .ite (.quote (.pair d d')) (.quote (.atom Truth.tt)) falseP
  have g : Gives H p (Data.atom Truth.tt).toVal :=
    ⟨1, _, rfl, .inr (.inr ⟨by simp [Data.toVal], by simp [Data.toVal], .inl ⟨h, rfl⟩⟩)⟩
  have e := (explicit_settles f p (.atom Truth.tt)).1 g
  have e' : Ev .nil p (.err (.notTruth (Data.pair d d').toVal)) :=
    .ite_bad .quote (by simp [Data.toVal]) (by simp [Data.toVal])
  cases Ev.one e e'

#print axioms explicit_anywhere
#print axioms explicit_settles
#print axioms fits_iff
#print axioms ours_fits
#print axioms loose_if_found
end Kamea.Lisp
