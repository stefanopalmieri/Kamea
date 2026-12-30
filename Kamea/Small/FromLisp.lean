import Kamea.Lisp.Tower
import Kamea.Small.Basic

/-! # The Lisp, translated into the six forms
`tr p` is the ten-form Lisp's program `p` (`Kamea/Lisp/Basic.lean`) as a program of the six-form language
(`Kamea/Small/Basic.lean`). It is made piece by piece: the translation of a program is put together from
the translations of its parts.

* `same_answer`: `p` and `tr p` have the same function-free results: the same value, or the same
  error with the same thing at fault.
* `same_unbound`: and a variable that nothing binds is the same error too.
* `same_end`: `p` runs for ever exactly when `tr p` gives nothing.
* `tower_down`: and the six-form language can interpret the result, to any height.

Atoms are numbered (`Code`). In the six forms nothing can ask whether a value is a function: to
`split` one gives nothing. The Lisp can ask, by `pair?` and by its errors. So here every value
carries a mark of its kind, and every result a mark of whether it went well. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Kamea.Down
open Lisp (Truth)
abbrev S := Small.Prog
abbrev V := Small.Val
abbrev E := Small.Env

/-- Atoms are numbered, a different number for each. -/
class Code (A : Type) where
  num : A → Nat
  inj : ∀ {a b}, num a = num b → a = b

/-! ## Marks -/
/-- Yes, as data. No is nil. -/
def yes : Small.Data := .pair .nil .nil
/-- The mark of an atom. Of a pair it is `yes`, and of a function nil. -/
def atomM : Small.Data := .pair yes .nil
def okV (v : V) : V := .pair .nil v
def errV (k : Nat) (v : V) : V := .pair yes.toVal (.pair (Small.tag k).toVal v)
def atomV (n : Nat) : V := .pair atomM.toVal (Small.tag n).toVal
def pairV (x y : V) : V := .pair yes.toVal (.pair x y)
def fnV (f : V) : V := .pair .nil f

/-! ## Pieces of program -/
def ok (p : S) : S := .cons .nil p
def err (k : Nat) (p : S) : S := .cons (Small.text yes) (.cons (Small.text (Small.tag k)) p)
/-- Go on with the value of `m`, as variable 0, two further in; or pass its error up. -/
def bind (m k : S) : S := .split m .nil (.split (.var 1) k (.cons (Small.text yes) (.var 2)))
/-- What kind is variable `i`? The payload is variable 0 for a function (two further in), 2 for
a pair (four further in), 4 for an atom (six further in). -/
def sel (i : Nat) (f p a : S) : S := .split (.var i) .nil (.split (.var 1) f (.split (.var 1) p a))

/-- Are two numbers the same? Variables: 0 and 1 the numbers, 2 the program itself. -/
def eqBody : S :=
  .split (.var 1) (.split (.var 0) (Small.text yes) .nil)
    (.split (.var 2) .nil (.app (.app (.app (.var 6) (.var 6)) (.var 2)) (.var 0)))
def eqS : S := .lam (.lam (.lam eqBody))
def eqp (a b : S) : S := .app (.app (.app eqS eqS) a) b

section
variable {A : Type} [DecidableEq A] [Truth A] [Code A]
open Code
def encD : Lisp.Data A → Small.Data
  | .atom a => .pair atomM (Small.tag (num a))
  | .pair x y => .pair yes (.pair (encD x) (encD y))
def truthP (b : Bool) : S := Small.text (encD (.atom (if b then (Truth.tt : A) else Truth.ff)))

/-- An operation on variable 0. -/
def unS (A : Type) [Truth A] [Code A] : Lisp.Un → S
  | .car => sel 0 (err 2 (.var 2)) (.split (.var 2) .nil (ok (.var 1))) (err 2 (.var 6))
  | .cdr => sel 0 (err 2 (.var 2)) (.split (.var 2) .nil (ok (.var 0))) (err 2 (.var 6))
  | .pairp => sel 0 (ok (truthP (A := A) false)) (ok (truthP (A := A) true)) (ok (truthP (A := A) false))
/-- An operation on variables 2 and 0. -/
def binS (A : Type) [Truth A] [Code A] : Lisp.Bin → S
  | .cons => ok (.cons (Small.text yes) (.cons (.var 2) (.var 0)))
  | .eq => sel 2 (err 3 (.var 4)) (err 3 (.var 6))
      (sel 6 (err 3 (.var 8)) (err 3 (.var 10))
        (.split (eqp (.var 10) (.var 4)) (ok (truthP (A := A) false)) (ok (truthP (A := A) true))))
/-- Is variable 0 false (nil), true (`yes`), or neither (`atomM`)? -/
def test (A : Type) [Truth A] [Code A] : S :=
  sel 0 (Small.text atomM) (Small.text atomM)
    (.split (eqp (.var 4) (Small.text (Small.tag (num (Truth.ff : A)))))
      (.split (eqp (.var 4) (Small.text (Small.tag (num (Truth.tt : A))))) (Small.text atomM) (Small.text yes))
      .nil)
def callS : S := sel 2 (.app (.var 0) (.var 2)) (err 1 (.var 6)) (err 1 (.var 8))
/-- Everything `k` further in. -/
def up (k : Nat) (xs : List Nat) : List Nat := xs.map (· + k)
/-- **The translation.** `xs` says which variable here is each variable of the Lisp's. -/
def put (xs : List Nat) : Lisp.Prog A → S
  | .quote d => ok (Small.text (encD d))
  | .var n => match xs[n]? with | some j => ok (.var j) | none => err 0 .nil
  | .lam b => ok (.cons .nil (.lam (put (0 :: up 1 xs) b)))
  | .app f x => bind (put xs f) (bind (put (up 2 xs) x) callS)
  | .ite c t e => bind (put xs c)
      (.split (test A) (put (up 2 xs) e) (.split (.var 1) (put (up 4 xs) t) (err 4 (.var 4))))
  | .un o a => bind (put xs a) (unS A o)
  | .bin o a b => bind (put xs a) (bind (put (up 2 xs) b) (binS A o))
def tr (p : Lisp.Prog A) : S := put [] p

/-! ## What stands for what -/
mutual
inductive VR : Lisp.Val A → V → Prop
  | atom {a} : VR (.atom a) (atomV (num a))
  | pair {x y x' y'} : VR x x' → VR y y' → VR (.pair x y) (pairV x' y')
  | fn {b ρ xs σ} : ER xs ρ σ → VR (.fn b ρ) (fnV (.fn (put (0 :: up 1 xs) b) σ))
inductive ER : List Nat → Lisp.Env A → E → Prop
  | nil {σ} : ER [] .nil σ
  | cons {j xs v w ρ σ} : σ.get j = some w → VR v w → ER xs ρ σ → ER (j :: xs) (.cons v ρ) σ
end
inductive RR : Lisp.Res A → V → Prop
  | val {v w} : VR v w → RR (.val v) (okV w)
  | unbound : RR (.err .unbound) (errV 0 .nil)
  | notFn {v w} : VR v w → RR (.err (.notFn v)) (errV 1 w)
  | notPair {v w} : VR v w → RR (.err (.notPair v)) (errV 2 w)
  | notAtom {v w} : VR v w → RR (.err (.notAtom v)) (errV 3 w)
  | notTruth {v w} : VR v w → RR (.err (.notTruth v)) (errV 4 w)
theorem RR.err {e : Lisp.Err A} {r} (h : RR (.err e) r) : ∃ k w, r = errV k w := by cases h <;> exact ⟨_, _, rfl⟩
theorem ER.up1 {xs : List Nat} {ρ : Lisp.Env A} {σ : E} (w : V) (h : ER xs ρ σ) : ER (up 1 xs) ρ (.cons w σ) := by
  induction h using ER.rec (motive_1 := fun _ _ _ => True) with
  | nil => exact .nil
  | cons e v _ _ i => exact .cons e v i
  | _ => trivial
theorem up_up (a b : Nat) (xs : List Nat) : up a (up b xs) = up (b + a) xs := by
  simp [up, Function.comp_def, Nat.add_assoc]
theorem ER.up2 {xs : List Nat} {ρ : Lisp.Env A} {σ : E} (w v : V) (h : ER xs ρ σ) :
    ER (up 2 xs) ρ (.cons w (.cons v σ)) := by
  have := (h.up1 v).up1 w; rwa [up_up] at this
theorem ER.up4 {xs : List Nat} {ρ : Lisp.Env A} {σ : E} (w v x y : V) (h : ER xs ρ σ) :
    ER (up 4 xs) ρ (.cons w (.cons v (.cons x (.cons y σ)))) := by
  have := (h.up2 x y).up2 w v; rwa [up_up] at this
theorem ER.get {xs : List Nat} {ρ : Lisp.Env A} {σ : E} (h : ER xs ρ σ) : ∀ n,
    (∃ j v w, xs[n]? = some j ∧ ρ.get n = .val v ∧ σ.get j = some w ∧ VR v w) ∨
    (xs[n]? = none ∧ ρ.get n = .err .unbound) := by
  induction h using ER.rec (motive_1 := fun _ _ _ => True) with
  | nil => intro n; right; cases n <;> exact ⟨rfl, rfl⟩
  | cons e v _ _ i => intro n; cases n with | zero => exact .inl ⟨_, _, _, rfl, rfl, e, v⟩ | succ n => exact i n
  | _ => trivial
end

/-! ## The pieces do what they say -/
theorem text' {d : Small.Data} {ρ : E} : Small.Ev ρ (Small.text d) d.toVal := Small.text_is d ρ
theorem ok_is {ρ : E} {p v} (h : Small.Ev ρ p v) : Small.Ev ρ (ok p) (okV v) := .cons .nil h
theorem err_is {ρ : E} {k p v} (h : Small.Ev ρ p v) : Small.Ev ρ (err k p) (errV k v) := .cons text' (.cons text' h)
theorem bind_ok {ρ : E} {m k v r} (h : Small.Ev ρ m (okV v)) (h' : Small.Ev (.cons v (.cons .nil ρ)) k r) :
    Small.Ev ρ (bind m k) r := .some h (.none (.var rfl) h')
theorem bind_err {ρ : E} {m k n v} (h : Small.Ev ρ m (errV n v)) : Small.Ev ρ (bind m k) (errV n v) :=
  .some h (.some (.var rfl) (.cons text' (.var rfl)))
theorem sel_fn {ρ : E} {i f p a v r} (e : ρ.get i = some (fnV v)) (h : Small.Ev (.cons v (.cons .nil ρ)) f r) :
    Small.Ev ρ (sel i f p a) r := .some (.var e) (.none (.var rfl) h)
theorem sel_pair {ρ : E} {i f p a x y r} (e : ρ.get i = some (pairV x y))
    (h : Small.Ev (.cons .nil (.cons .nil (.cons (.pair x y) (.cons yes.toVal ρ)))) p r) :
    Small.Ev ρ (sel i f p a) r := .some (.var e) (.some (.var rfl) (.none (.var rfl) h))
theorem sel_atom {ρ : E} {i f p a n r} (e : ρ.get i = some (atomV n))
    (h : Small.Ev (.cons .nil (.cons .nil (.cons .nil (.cons yes.toVal (.cons (Small.tag n).toVal (.cons atomM.toVal ρ)))))) a r) :
    Small.Ev ρ (sel i f p a) r := .some (.var e) (.some (.var rfl) (.some (.var rfl) h))
def ans (b : Bool) : V := if b then yes.toVal else .nil
theorem eqBody_is : ∀ (m n : Nat) (τ σ : E), Small.Ev (.cons (Small.tag n).toVal (.cons (Small.tag m).toVal
    (.cons (.fn (.lam (.lam eqBody)) τ) σ))) eqBody (ans (decide (m = n)))
  | 0, 0, _, _ => .none (.var rfl) (.none (.var rfl) text')
  | 0, _+1, _, _ => .none (.var rfl) (.some (.var rfl) .nil)
  | _+1, 0, _, _ => .some (.var rfl) (.none (.var rfl) .nil)
  | m+1, n+1, τ, _ => by
    have := eqBody_is m n τ τ
    rw [show decide (m+1 = n+1) = decide (m = n) by simp]
    exact .some (.var rfl) (.some (.var rfl)
      (.app (.app (.app (.var rfl) (.var rfl) .lam) (.var rfl) .lam) (.var rfl) this))
theorem eqp_is {ρ : E} {a b m n} (h : Small.Ev ρ a (Small.tag m).toVal) (h' : Small.Ev ρ b (Small.tag n).toVal) :
    Small.Ev ρ (eqp a b) (ans (decide (m = n))) :=
  .app (.app (.app .lam .lam .lam) h .lam) h' (eqBody_is m n ρ ρ)

section
variable {A : Type} [DecidableEq A] [Truth A] [Code A]
open Code
theorem VR.data : ∀ d : Lisp.Data A, VR d.toVal (encD d).toVal
  | .atom _ => .atom | .pair x y => .pair (VR.data x) (VR.data y)
theorem truth_is (b : Bool) : VR (A := A) (Lisp.truth b) (encD (.atom (if b then (Truth.tt : A) else Truth.ff))).toVal := .atom
theorem eq_yes {ρ : E} {x y : S} {a : A} (h : Small.Ev ρ x (Small.tag (num a)).toVal)
    (h' : Small.Ev ρ y (Small.tag (num a)).toVal) : Small.Ev ρ (eqp x y) (.pair .nil .nil) := by
  have := eqp_is h h'; rwa [decide_eq_true rfl] at this
theorem eq_no {ρ : E} {x y : S} {a b : A} (n : a ≠ b) (h : Small.Ev ρ x (Small.tag (num a)).toVal)
    (h' : Small.Ev ρ y (Small.tag (num b)).toVal) : Small.Ev ρ (eqp x y) .nil := by
  have := eqp_is h h'; rwa [decide_eq_false (fun e => n (Code.inj e))] at this
theorem un_is {v : Lisp.Val A} {w : V} {σ : E} (h : VR v w) (o : Lisp.Un) :
    ∃ r, Small.Ev (.cons w σ) (unS A o) r ∧ RR (o.on v) r := by
  cases h with
  | atom =>
    cases o with
    | pairp => exact ⟨_, sel_atom rfl (ok_is text'), .val (truth_is false)⟩
    | _ => exact ⟨_, sel_atom rfl (err_is (.var rfl)), .notPair .atom⟩
  | pair a b =>
    cases o with
    | car => exact ⟨_, sel_pair rfl (.some (.var rfl) (ok_is (.var rfl))), .val a⟩
    | cdr => exact ⟨_, sel_pair rfl (.some (.var rfl) (ok_is (.var rfl))), .val b⟩
    | pairp => exact ⟨_, sel_pair rfl (ok_is text'), .val (truth_is true)⟩
  | fn a =>
    cases o with
    | pairp => exact ⟨_, sel_fn rfl (ok_is text'), .val (truth_is false)⟩
    | _ => exact ⟨_, sel_fn rfl (err_is (.var rfl)), .notPair (.fn a)⟩
theorem bin_is {v v' : Lisp.Val A} {w w' x : V} {σ : E} (h : VR v w) (h' : VR v' w') (o : Lisp.Bin) :
    ∃ r, Small.Ev (.cons w' (.cons x (.cons w σ))) (binS A o) r ∧ RR (o.on v v') r := by
  cases o with
  | cons => exact ⟨_, ok_is (.cons text' (.cons (.var rfl) (.var rfl))), .val (.pair h h')⟩
  | eq =>
    cases h with
    | fn a => exact ⟨_, sel_fn rfl (err_is (.var rfl)), .notAtom (.fn a)⟩
    | pair a b => exact ⟨_, sel_pair rfl (err_is (.var rfl)), .notAtom (.pair a b)⟩
    | @atom a =>
      cases h' with
      | fn c => exact ⟨_, sel_atom rfl (sel_fn rfl (err_is (.var rfl))), .notAtom (.fn c)⟩
      | pair c d => exact ⟨_, sel_atom rfl (sel_pair rfl (err_is (.var rfl))), .notAtom (.pair c d)⟩
      | @atom b =>
        refine ⟨okV (encD (.atom (if decide (a = b) then (Truth.tt : A) else Truth.ff))).toVal,
          sel_atom rfl (sel_atom rfl ?_), .val (truth_is (decide (a = b)))⟩
        by_cases k : a = b
        · subst k; rw [decide_eq_true rfl]; exact .some (eq_yes (a := a) (.var rfl) (.var rfl)) (ok_is text')
        · rw [decide_eq_false k]; exact .none (eq_no k (.var rfl) (.var rfl)) (ok_is text')
theorem test_tt {σ : E} : Small.Ev (.cons (atomV (num (Truth.tt : A))) σ) (test A) yes.toVal :=
  sel_atom rfl (.none (eq_no Truth.ne (.var rfl) text') (.some (eq_yes (.var rfl) text') text'))
theorem test_ff {σ : E} : Small.Ev (.cons (atomV (num (Truth.ff : A))) σ) (test A) .nil :=
  sel_atom rfl (.some (eq_yes (.var rfl) text') .nil)
theorem test_bad {v : Lisp.Val A} {w : V} {σ : E} (h : VR v w) (n : v ≠ .atom Truth.tt) (n' : v ≠ .atom Truth.ff) :
    Small.Ev (.cons w σ) (test A) atomM.toVal := by
  cases h with
  | fn => exact sel_fn rfl text'
  | pair => exact sel_pair rfl text'
  | @atom a =>
    have k : a ≠ Truth.tt := fun e => n (by rw [e])
    have k' : a ≠ Truth.ff := fun e => n' (by rw [e])
    exact sel_atom rfl (.none (eq_no k' (.var rfl) text') (.none (eq_no k (.var rfl) text') text'))

/-! ## Whatever the Lisp gives, the translation gives -/
theorem does {ρ : Lisp.Env A} {p : Lisp.Prog A} {r : Lisp.Res A} (h : Lisp.Ev ρ p r) :
    ∀ {xs σ}, ER xs ρ σ → ∃ r', Small.Ev σ (put xs p) r' ∧ RR r r' := by
  induction h with
  | quote => intro xs σ hρ; exact ⟨_, ok_is text', .val (.data _)⟩
  | @var ρ n =>
    intro xs σ hρ
    rcases hρ.get n with ⟨j, v, w, e, e', g, k⟩ | ⟨e, e'⟩
    · simp only [put, e, e']; exact ⟨_, ok_is (.var g), .val k⟩
    · simp only [put, e, e']; exact ⟨_, err_is .nil, .unbound⟩
  | lam => intro xs σ hρ; exact ⟨_, ok_is (.cons .nil .lam), .val (.fn hρ)⟩
  | app _ _ _ i1 i2 i3 =>
    intro xs σ hρ
    obtain ⟨_, q1, s1⟩ := i1 hρ; cases s1 with | val s1 =>
    cases s1 with | fn hσ =>
    obtain ⟨_, q2, s2⟩ := i2 (hρ.up2 _ _); cases s2 with | val s2 =>
    obtain ⟨r', q3, s3⟩ := i3 (.cons (j := 0) (σ := .cons _ _) rfl s2 (hσ.up1 _))
    exact ⟨r', bind_ok q1 (bind_ok q2 (sel_fn rfl (.app (.var rfl) (.var rfl) q3))), s3⟩
  | app_e1 _ i => intro xs σ hρ; obtain ⟨_, q, s⟩ := i hρ; obtain ⟨_, _, rfl⟩ := s.err; exact ⟨_, bind_err q, s⟩
  | app_e2 _ _ i1 i2 =>
    intro xs σ hρ
    obtain ⟨_, q1, s1⟩ := i1 hρ; cases s1
    obtain ⟨_, q, s⟩ := i2 (hρ.up2 _ _); obtain ⟨_, _, rfl⟩ := s.err; exact ⟨_, bind_ok q1 (bind_err q), s⟩
  | app_no _ _ n i1 i2 =>
    intro xs σ hρ
    obtain ⟨_, q1, s1⟩ := i1 hρ; cases s1 with | val s1 =>
    obtain ⟨_, q2, s2⟩ := i2 (hρ.up2 _ _); cases s2 with | val s2 =>
    refine ⟨_, bind_ok q1 (bind_ok q2 ?_), .notFn s1⟩
    cases s1 with
    | fn => exact absurd rfl (n _ _)
    | pair => exact sel_pair rfl (err_is (.var rfl))
    | atom => exact sel_atom rfl (err_is (.var rfl))
  | ite_e _ i => intro xs σ hρ; obtain ⟨_, q, s⟩ := i hρ; obtain ⟨_, _, rfl⟩ := s.err; exact ⟨_, bind_err q, s⟩
  | ite_no _ _ i1 i2 =>
    intro xs σ hρ
    obtain ⟨_, q1, s1⟩ := i1 hρ; cases s1 with | val s1 =>
    cases s1
    obtain ⟨r', q, s⟩ := i2 (hρ.up2 _ _); exact ⟨r', bind_ok q1 (.none test_ff q), s⟩
  | ite_yes _ _ i1 i2 =>
    intro xs σ hρ
    obtain ⟨_, q1, s1⟩ := i1 hρ; cases s1 with | val s1 =>
    cases s1
    obtain ⟨r', q, s⟩ := i2 (hρ.up4 _ _ _ _)
    exact ⟨r', bind_ok q1 (.some test_tt (.none (.var rfl) q)), s⟩
  | ite_bad _ n n' i =>
    intro xs σ hρ
    obtain ⟨_, q1, s1⟩ := i hρ; cases s1 with | val s1 =>
    exact ⟨_, bind_ok q1 (.some (test_bad s1 n n') (.some (.var rfl) (err_is (.var rfl)))), .notTruth s1⟩
  | un _ i =>
    intro xs σ hρ
    obtain ⟨_, q1, s1⟩ := i hρ; cases s1 with | val s1 =>
    obtain ⟨r', q, s⟩ := un_is s1 _; exact ⟨r', bind_ok q1 q, s⟩
  | un_e _ i => intro xs σ hρ; obtain ⟨_, q, s⟩ := i hρ; obtain ⟨_, _, rfl⟩ := s.err; exact ⟨_, bind_err q, s⟩
  | bin _ _ i1 i2 =>
    intro xs σ hρ
    obtain ⟨_, q1, s1⟩ := i1 hρ; cases s1 with | val s1 =>
    obtain ⟨_, q2, s2⟩ := i2 (hρ.up2 _ _); cases s2 with | val s2 =>
    obtain ⟨r', q, s⟩ := bin_is s1 s2 _; exact ⟨r', bind_ok q1 (bind_ok q2 q), s⟩
  | bin_e1 _ i => intro xs σ hρ; obtain ⟨_, q, s⟩ := i hρ; obtain ⟨_, _, rfl⟩ := s.err; exact ⟨_, bind_err q, s⟩
  | bin_e2 _ _ i1 i2 =>
    intro xs σ hρ
    obtain ⟨_, q1, s1⟩ := i1 hρ; cases s1
    obtain ⟨_, q, s⟩ := i2 (hρ.up2 _ _); obtain ⟨_, _, rfl⟩ := s.err; exact ⟨_, bind_ok q1 (bind_err q), s⟩

/-! ## And nothing else
It is enough that whenever the translation gives something, the Lisp does (`gives`), as each
gives one thing at most. -/
theorem bind_inv {ap ρ m k r} (h : Small.he ap ρ (bind m k) r) : ∃ r1, Small.he ap ρ m r1 ∧
    ∀ v, r1 = okV v → Small.he ap (.cons v (.cons .nil ρ)) k r := by
  simp only [bind, Small.he] at h
  rcases h with ⟨a, _⟩ | ⟨x, y, a, h⟩
  · exact ⟨_, a, fun v e => by cases e⟩
  · refine ⟨_, a, fun v e => ?_⟩
    cases e
    rcases h with ⟨_, b⟩ | ⟨_, _, b, _⟩
    · exact b
    · cases b
theorem callS_inv {n ρ g τ x w r} (h : Small.HE (n+1) (.cons w (.cons x (.cons (fnV (.fn g τ)) ρ))) callS r) :
    Small.HE n (.cons w τ) g r := by
  simpa [callS, sel, Small.HE, Small.he, Small.Env.get, fnV] using h
theorem HE_one {n ρ p r s} (h : Small.HE n ρ p r) (k : Small.Ev ρ p s) : r = s := (h.ev).one k
theorem gives : ∀ n (p : Lisp.Prog A) (xs : List Nat) (ρ : Lisp.Env A) (σ : E) (r' : V), ER xs ρ σ →
    Small.HE n σ (put xs p) r' → ∃ r, Lisp.Ev ρ p r := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; exact h.elim
  | succ n ih =>
  intro p
  induction p with
  | quote d => exact fun _ _ _ _ _ _ => ⟨_, .quote⟩
  | var i => exact fun _ _ _ _ _ _ => ⟨_, .var⟩
  | lam b _ => exact fun _ _ _ _ _ _ => ⟨_, .lam⟩
  | app f x i1 i2 =>
    intro xs ρ σ r' hρ h
    obtain ⟨r1, h1, k⟩ := bind_inv h
    obtain ⟨r, e1⟩ := i1 _ _ _ _ hρ h1
    obtain ⟨_, q1, s1⟩ := does e1 hρ
    cases r with
    | err e => exact ⟨_, .app_e1 e1⟩
    | val v =>
    cases s1 with | val s1 =>
    obtain ⟨r2, h2, k2⟩ := bind_inv (k _ (HE_one (n := n+1) h1 q1))
    obtain ⟨r, e2⟩ := i2 _ _ _ _ (hρ.up2 _ _) h2
    obtain ⟨_, q2, s2⟩ := does e2 (hρ.up2 _ _)
    cases r with
    | err e => exact ⟨_, .app_e2 e1 e2⟩
    | val w =>
    cases s2 with | val s2 =>
    have k3 := k2 _ (HE_one (n := n+1) h2 q2)
    cases s1 with
    | atom => exact ⟨_, .app_no e1 e2 (by simp)⟩
    | pair => exact ⟨_, .app_no e1 e2 (by simp)⟩
    | fn hσ =>
      obtain ⟨r, e3⟩ := ih _ _ _ _ _ (.cons (j := 0) (σ := .cons _ _) rfl s2 (hσ.up1 _)) (callS_inv k3)
      exact ⟨r, .app e1 e2 e3⟩
  | ite c t e i1 i2 i3 =>
    intro xs ρ σ r' hρ h
    obtain ⟨r1, h1, k⟩ := bind_inv h
    obtain ⟨r, e1⟩ := i1 _ _ _ _ hρ h1
    obtain ⟨_, q1, s1⟩ := does e1 hρ
    cases r with
    | err e => exact ⟨_, .ite_e e1⟩
    | val v =>
    cases s1 with | val s1 =>
    have k := k _ (HE_one (n := n+1) h1 q1)
    simp only [Small.he] at k
    by_cases y : v = .atom Truth.tt
    · subst y; cases s1
      rcases k with ⟨a, _⟩ | ⟨_, _, a, k⟩
      · cases HE_one (n := n+1) a test_tt
      · cases HE_one (n := n+1) a test_tt
        rcases k with ⟨_, k⟩ | ⟨_, _, b, _⟩
        · obtain ⟨r, e2⟩ := i2 _ _ _ _ (hρ.up4 _ _ _ _) k; exact ⟨r, .ite_yes e1 e2⟩
        · cases b
    · by_cases z : v = .atom Truth.ff
      · subst z; cases s1
        rcases k with ⟨_, k⟩ | ⟨_, _, a, _⟩
        · obtain ⟨r, e2⟩ := i3 _ _ _ _ (hρ.up2 _ _) k; exact ⟨r, .ite_no e1 e2⟩
        · cases HE_one (n := n+1) a test_ff
      · exact ⟨_, .ite_bad e1 y z⟩
  | un o a i =>
    intro xs ρ σ r' hρ h
    obtain ⟨r1, h1, _⟩ := bind_inv h
    obtain ⟨r, e1⟩ := i _ _ _ _ hρ h1
    cases r with | err e => exact ⟨_, .un_e e1⟩ | val v => exact ⟨_, .un e1⟩
  | bin o a b i1 i2 =>
    intro xs ρ σ r' hρ h
    obtain ⟨r1, h1, k⟩ := bind_inv h
    obtain ⟨r, e1⟩ := i1 _ _ _ _ hρ h1
    obtain ⟨_, q1, s1⟩ := does e1 hρ
    cases r with
    | err e => exact ⟨_, .bin_e1 e1⟩
    | val v =>
    cases s1 with | val s1 =>
    obtain ⟨r2, h2, _⟩ := bind_inv (k _ (HE_one (n := n+1) h1 q1))
    obtain ⟨r, e2⟩ := i2 _ _ _ _ (hρ.up2 _ _) h2
    cases r with | err e => exact ⟨_, .bin_e2 e1 e2⟩ | val v => exact ⟨_, .bin e1 e2⟩
theorem only {p : Lisp.Prog A} {r' : V} (h : Small.Ev .nil (tr p) r') : ∃ r, Lisp.Ev .nil p r ∧ RR r r' := by
  obtain ⟨n, k⟩ := h.he
  obtain ⟨r, e⟩ := gives _ p [] .nil .nil r' .nil k
  obtain ⟨_, q, s⟩ := does e .nil
  exact ⟨r, e, q.one h ▸ s⟩

/-! ## The statements -/
theorem tag_inj : ∀ {m n : Nat}, (Small.tag m).toVal = (Small.tag n).toVal → m = n
  | 0, 0, _ => rfl | 0, _+1, h => by cases h | _+1, 0, h => by cases h
  | _+1, _+1, h => by simp only [Small.tag, Small.Data.toVal, Small.Val.pair.injEq, true_and] at h; rw [tag_inj h]
theorem VR.data_l : ∀ {d : Lisp.Data A} {w}, VR d.toVal w → w = (encD d).toVal
  | .atom _, _, .atom => rfl
  | .pair _ _, _, .pair a b => by rw [VR.data_l a, VR.data_l b]; rfl
theorem VR.data_r : ∀ {d : Lisp.Data A} {v : Lisp.Val A}, VR v (encD d).toVal → v = d.toVal := by
  intro d
  induction d with
  | atom a =>
    intro v h; generalize e : (encD (.atom a)).toVal = w at h
    cases h with
    | atom => simp only [encD, Small.Data.toVal, atomV, Small.Val.pair.injEq] at e; rw [Code.inj (tag_inj e.2)]; rfl
    | pair => cases e
    | fn => cases e
  | pair x y i j =>
    intro v h; generalize e : (encD (.pair x y)).toVal = w at h
    cases h with
    | atom => cases e
    | pair a b => cases e; rw [i a, j b]; rfl
    | fn => cases e
/-- A result as data of the six forms. -/
def answer : Lisp.Plain A → Small.Data
  | .val d => .pair .nil (encD d)
  | .notFn d => .pair yes (.pair (Small.tag 1) (encD d))
  | .notPair d => .pair yes (.pair (Small.tag 2) (encD d))
  | .notAtom d => .pair yes (.pair (Small.tag 3) (encD d))
  | .notTruth d => .pair yes (.pair (Small.tag 4) (encD d))
theorem RR.plain_l {q : Lisp.Plain A} {r} (h : RR q.res r) : r = (answer q).toVal := by
  cases q <;> (cases h; rename_i h; rw [VR.data_l h]; rfl)
theorem RR.plain_r {q : Lisp.Plain A} {r : Lisp.Res A} (h : RR r (answer q).toVal) : r = q.res := by
  cases q <;> (generalize e : (answer (A := A) _).toVal = w at h; cases h <;> cases e; rename_i h; rw [VR.data_r h]; rfl)
/-- **The translation changes no answer.** -/
theorem same_answer (p : Lisp.Prog A) (q : Lisp.Plain A) :
    Small.Ev .nil (tr p) (answer q).toVal ↔ Lisp.Ev .nil p q.res := by
  constructor
  · intro h; obtain ⟨r, e, s⟩ := only h; rwa [s.plain_r] at e
  · intro h; obtain ⟨r, e, s⟩ := does h .nil; rwa [s.plain_l] at e
theorem same_unbound (p : Lisp.Prog A) : Small.Ev .nil (tr p) (errV 0 .nil) ↔ Lisp.Ev .nil p (.err .unbound) := by
  constructor
  · intro h; obtain ⟨r, e, s⟩ := only h; generalize k : errV 0 .nil = w at s; cases s <;> cases k; exact e
  · intro h; obtain ⟨r, e, s⟩ := does h .nil; cases s; exact e
/-- **And it ends exactly when the program does.** -/
theorem same_end (p : Lisp.Prog A) : (∃ r, Small.Ev .nil (tr p) r) ↔ ∃ r, Lisp.Ev .nil p r :=
  ⟨fun ⟨_, h⟩ => let ⟨r, e, _⟩ := only h; ⟨r, e⟩, fun ⟨_, h⟩ => let ⟨r, e, _⟩ := does h .nil; ⟨r, e⟩⟩

/-! ## Interpreted in its turn -/
theorem text_cl (d : Small.Data) (k : Nat) : Small.closedAt k (Small.text d) := Small.text_closed d k
theorem put_closed : ∀ (p : Lisp.Prog A) (xs : List Nat) (k : Nat), (∀ j ∈ xs, j < k) → Small.closedAt k (put xs p) := by
  have hup : ∀ {xs : List Nat} {k} c, (∀ j ∈ xs, j < k) → ∀ j ∈ up c xs, j < k + c := by
    intro xs k c h j hj; simp only [up, List.mem_map] at hj; obtain ⟨i, hi, rfl⟩ := hj; have := h i hi; omega
  have hb : ∀ {m k' : S} {k}, Small.closedAt k m → Small.closedAt (k+2) k' → Small.closedAt k (bind m k') := by
    intro m k' k h h'; simp only [bind, Small.closedAt, text_cl]; exact ⟨h, trivial, by omega, h', trivial, by omega⟩
  intro p
  induction p with
  | quote d => intro xs k h; exact ⟨trivial, text_cl _ _⟩
  | var n =>
    intro xs k h; simp only [put]; split
    · rename_i j e; exact ⟨trivial, h j (List.mem_of_getElem? e)⟩
    · exact ⟨text_cl _ _, text_cl _ _, trivial⟩
  | lam b i =>
    intro xs k h; refine ⟨trivial, trivial, i _ _ fun j hj => ?_⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · omega
    · exact hup 1 h j hj
  | app f x i1 i2 =>
    intro xs k h; refine hb (i1 _ _ h) (hb (i2 _ _ (hup 2 h)) ?_)
    simp [callS, sel, err, Small.closedAt, text_cl]
  | ite c t e i1 i2 i3 =>
    intro xs k h; refine hb (i1 _ _ h) ⟨?_, i3 _ _ (hup 2 h), ?_, i2 _ _ (hup 4 h), ?_⟩
    · simp [test, sel, eqp, eqS, eqBody, Small.closedAt, text_cl]
    · simp [Small.closedAt]
    · simp [err, Small.closedAt, text_cl]
  | un o a i =>
    intro xs k h; refine hb (i _ _ h) ?_
    cases o <;> simp [unS, sel, ok, err, truthP, Small.closedAt, text_cl]
  | bin o a b i1 i2 =>
    intro xs k h; refine hb (i1 _ _ h) (hb (i2 _ _ (hup 2 h)) ?_)
    cases o <;> simp [binS, sel, ok, err, truthP, eqp, eqS, eqBody, Small.closedAt, text_cl]
/-- **The six forms, interpreting themselves to any height, run the Lisp.** -/
theorem tower_down (p : Lisp.Prog A) (q : Lisp.Plain A) (n : Nat) :
    Small.Ev .nil (Small.tower n (tr p)) (answer q).toVal ↔ Lisp.Ev .nil p q.res :=
  (Small.tower_correct (put_closed p [] 0 (by simp)) (answer q) n).trans (same_answer p q)

#print axioms same_answer
#print axioms same_unbound
#print axioms same_end
#print axioms tower_down
end
end Kamea.Down
