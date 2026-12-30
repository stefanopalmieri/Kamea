import Kamea.Interface.SelfDescription
import Kamea.KernelRfl

/-! # A Lisp on the base
A small Lisp in the manner of McCarthy's of 1960, and its interpreter written as ONE rule
of the seven-ability system (`Kamea/Interface/SelfDescription.lean`): `lisp`. `lisp_correct`
says the system does exactly what the language's own definition `Ev` says.

* Atoms: any type `A`, two of them named true and false (`Truth`).
* `eq?` is for atoms. Of a pair or a function it is an error, as is every other question
  that does not apply. Nothing asks whether two alike things are "the very same one".
* A function is something built: its body united with the values it holds (`Val.fn`). The
  language has no form that opens one.
* `if` takes its first branch on true and its second on false. Anything else is an error, as
  it is for McCarthy, whose tests are only ever true or false. Where a program has a result
  that is not this error, taking everything but false as true would give the same one, so
  the choice can be loosened later without changing such programs. -/
namespace Kamea.Lisp
open SelfDescription

/-! ## The language -/
class Truth (A : Type) where
  tt : A
  ff : A
  ne : tt ≠ ff

/-- What a program can write down. -/
inductive Data (A : Type) | atom (a : A) | pair (x y : Data A)

inductive Un | car | cdr | pairp deriving DecidableEq
inductive Bin | cons | eq deriving DecidableEq

/-- Programs. `var n` is the variable `n` binders out. -/
inductive Prog (A : Type)
  | quote (d : Data A)
  | var (n : Nat)
  | lam (b : Prog A)
  | app (f x : Prog A)
  | ite (c t e : Prog A)
  | un (o : Un) (a : Prog A)
  | bin (o : Bin) (a b : Prog A)

mutual
inductive Val (A : Type)
  | atom (a : A)
  | pair (x y : Val A)
  | fn (b : Prog A) (ρ : Env A)
inductive Env (A : Type)
  | nil
  | cons (v : Val A) (ρ : Env A)
end

/-- What can go wrong, and with what. -/
inductive Err (A : Type)
  | unbound | notFn (v : Val A) | notPair (v : Val A) | notAtom (v : Val A) | notTruth (v : Val A)
inductive Res (A : Type) | val (v : Val A) | err (e : Err A)

variable {A : Type}

def Data.toVal : Data A → Val A
  | .atom a => .atom a
  | .pair x y => .pair x.toVal y.toVal
def Env.get : Env A → Nat → Res A
  | .nil, _ => .err .unbound
  | .cons v _, 0 => .val v
  | .cons _ ρ, n+1 => ρ.get n

section
variable [DecidableEq A] [Truth A]
def truth (b : Bool) : Val A := .atom (if b then Truth.tt else Truth.ff)
def Un.on : Un → Val A → Res A
  | .car, .pair x _ => .val x
  | .cdr, .pair _ y => .val y
  | .car, v | .cdr, v => .err (.notPair v)
  | .pairp, .pair _ _ => .val (truth true)
  | .pairp, _ => .val (truth false)
def Bin.on : Bin → Val A → Val A → Res A
  | .cons, v, w => .val (.pair v w)
  | .eq, .atom a, .atom b => .val (truth (decide (a = b)))
  | .eq, .atom _, w => .err (.notAtom w)
  | .eq, v, _ => .err (.notAtom v)

/-- **The language.** `Ev ρ p r`: with the variables `ρ`, the program `p` comes to `r`.
A program that runs for ever comes to nothing. Operator before operand, left before right. -/
inductive Ev : Env A → Prog A → Res A → Prop
  | quote {ρ d} : Ev ρ (.quote d) (.val d.toVal)
  | var {ρ n} : Ev ρ (.var n) (ρ.get n)
  | lam {ρ b} : Ev ρ (.lam b) (.val (.fn b ρ))
  | app {ρ f x b ρ' w r} : Ev ρ f (.val (.fn b ρ')) → Ev ρ x (.val w) → Ev (.cons w ρ') b r →
      Ev ρ (.app f x) r
  | app_e1 {ρ f x e} : Ev ρ f (.err e) → Ev ρ (.app f x) (.err e)
  | app_e2 {ρ f x v e} : Ev ρ f (.val v) → Ev ρ x (.err e) → Ev ρ (.app f x) (.err e)
  | app_no {ρ f x v w} : Ev ρ f (.val v) → Ev ρ x (.val w) → (∀ b ρ', v ≠ .fn b ρ') →
      Ev ρ (.app f x) (.err (.notFn v))
  | ite_e {ρ c t e x} : Ev ρ c (.err x) → Ev ρ (.ite c t e) (.err x)
  | ite_no {ρ c t e r} : Ev ρ c (.val (.atom Truth.ff)) → Ev ρ e r → Ev ρ (.ite c t e) r
  | ite_yes {ρ c t e r} : Ev ρ c (.val (.atom Truth.tt)) → Ev ρ t r → Ev ρ (.ite c t e) r
  | ite_bad {ρ c t e v} : Ev ρ c (.val v) → v ≠ .atom Truth.tt → v ≠ .atom Truth.ff →
      Ev ρ (.ite c t e) (.err (.notTruth v))
  | un {ρ o a v} : Ev ρ a (.val v) → Ev ρ (.un o a) (o.on v)
  | un_e {ρ o a e} : Ev ρ a (.err e) → Ev ρ (.un o a) (.err e)
  | bin {ρ o a b v w} : Ev ρ a (.val v) → Ev ρ b (.val w) → Ev ρ (.bin o a b) (o.on v w)
  | bin_e1 {ρ o a b e} : Ev ρ a (.err e) → Ev ρ (.bin o a b) (.err e)
  | bin_e2 {ρ o a b v e} : Ev ρ a (.val v) → Ev ρ b (.err e) → Ev ρ (.bin o a b) (.err e)
end

/-! ## Written as built things
The quales: the seven marks, the tags below, and the atoms. -/
inductive Tag
  | quote | here | out | lam | app | app1 | app2 | ite | ite1 | un | un1 | bin | bin1 | bin2
  | car | cdr | pairp | cons | eq
  | atom | pair | fn | err | unbound | notFn | notPair | notAtom | notTruth | nil
  deriving DecidableEq

abbrev B (A : Type) := Built (Tag ⊕ A)
abbrev R (A : Type) := Rule (Tag ⊕ A)
abbrev T (t : Tag) : B A := .quale (.inr (.inl t))
abbrev at' (a : A) : B A := .quale (.inr (.inr a))

def Un.tag : Un → Tag | .car => .car | .cdr => .cdr | .pairp => .pairp
def Bin.tag : Bin → Tag | .cons => .cons | .eq => .eq

def encD : Data A → B A
  | .atom a => .two (T .atom) (at' a)
  | .pair x y => .two (T .pair) (.two (encD x) (encD y))
def encVar : Nat → B A
  | 0 => .two (T .here) (T .nil)
  | n+1 => .two (T .out) (encVar n)
def encP : Prog A → B A
  | .quote d => .two (T .quote) (encD d)
  | .var n => encVar n
  | .lam b => .two (T .lam) (encP b)
  | .app f x => .two (T .app) (.two (encP f) (encP x))
  | .ite c t e => .two (T .ite) (.two (encP c) (.two (encP t) (encP e)))
  | .un o a => .two (T .un) (.two (T o.tag) (encP a))
  | .bin o a b => .two (T .bin) (.two (T o.tag) (.two (encP a) (encP b)))
mutual
def encV : Val A → B A
  | .atom a => .two (T .atom) (at' a)
  | .pair x y => .two (T .pair) (.two (encV x) (encV y))
  | .fn b ρ => .two (T .fn) (.two (encP b) (encE ρ))
def encE : Env A → B A
  | .nil => T .nil
  | .cons v ρ => .two (encV v) (encE ρ)
end
def encErr : Err A → B A
  | .unbound => T .unbound
  | .notFn v => .two (T .notFn) (encV v)
  | .notPair v => .two (T .notPair) (encV v)
  | .notAtom v => .two (T .notAtom) (encV v)
  | .notTruth v => .two (T .notTruth) (encV v)
def encR : Res A → B A
  | .val v => encV v
  | .err e => .two (T .err) (encErr e)
/-- What the system is shown: a program and its variables. -/
def shown (p : Prog A) (ρ : Env A) : B A := .two (encP p) (encE ρ)

/-! ## The interpreter -/
section
variable (A) [DecidableEq A] [Truth A]
def tg : R A := .left (.left .whole)
def P : R A := .right (.left .whole)
def E : R A := .right .whole
variable {A}
def K (t : Tag) : R A := .keep (T t)
/-- Is the quale at `a` the tag `t`? -/
def is (a : R A) (t : Tag) (c d : R A) : R A := .same a (K t) c d
def ev (p e : R A) : R A := .again (.unite p e)
/-- Go on with something held, keeping the variables. -/
def next (t : Tag) (p : R A) : R A := .again (.unite (.unite (K t) p) (E A))
def bad (t : Tag) (v : R A) : R A := .unite (K .err) (.unite (K t) v)
def yes : R A := .unite (K .atom) (.keep (at' Truth.tt))
def no : R A := .unite (K .atom) (.keep (at' Truth.ff))

variable (A)
def lisp : R A :=
  let p := P A; let e := E A
  is (tg A) .quote p <|
  is (tg A) .here (is e .nil (.unite (K .err) (K .unbound)) (.left e)) <|
  is (tg A) .out (is e .nil (.unite (K .err) (K .unbound)) (ev p (.right e))) <|
  is (tg A) .lam (.unite (K .fn) (.unite p e)) <|
  -- application: the operator, then the operand, then the body
  is (tg A) .app (next .app1 (.unite (ev (.left p) e) (.right p))) <|
  is (tg A) .app1 (is (.left (.left p)) .err (.left p)
    (next .app2 (.unite (.left p) (ev (.right p) e)))) <|
  is (tg A) .app2 (is (.left (.right p)) .err (.right p)
    (is (.left (.left p)) .fn
      (ev (.left (.right (.left p))) (.unite (.right p) (.right (.right (.left p)))))
      (bad .notFn (.left p)))) <|
  is (tg A) .ite (next .ite1 (.unite (ev (.left p) e) (.right p))) <|
  is (tg A) .ite1 (is (.left (.left p)) .err (.left p)
    (.same (.right (.left p)) (.keep (at' Truth.tt)) (ev (.left (.right p)) e)
      (.same (.right (.left p)) (.keep (at' Truth.ff)) (ev (.right (.right p)) e)
        (bad .notTruth (.left p))))) <|
  is (tg A) .un (next .un1 (.unite (.left p) (ev (.right p) e))) <|
  is (tg A) .un1 (is (.left (.right p)) .err (.right p) <|
    is (.left p) .pairp (is (.left (.right p)) .pair yes no) <|
    is (.left (.right p)) .pair
      (is (.left p) .car (.left (.right (.right p))) (.right (.right (.right p))))
      (bad .notPair (.right p))) <|
  is (tg A) .bin (next .bin1 (.unite (.left p) (.unite (ev (.left (.right p)) e) (.right (.right p))))) <|
  is (tg A) .bin1 (is (.left (.left (.right p))) .err (.left (.right p))
    (next .bin2 (.unite (.left p) (.unite (.left (.right p)) (ev (.right (.right p)) e))))) <|
  is (.left (.right (.right p))) .err (.right (.right p)) <|
    is (.left p) .cons (.unite (K .pair) (.right p)) <|
    is (.left (.left (.right p))) .atom
      (is (.left (.right (.right p))) .atom
        (.same (.right (.left (.right p))) (.right (.right (.right p))) yes no)
        (bad .notAtom (.right (.right p))))
      (bad .notAtom (.left (.right p)))
end

/-! ## Counting only the uses of `again`
`run` counts every step. Here only `again` costs, so each part of `lisp` is an equation. -/
section
variable {X : Type} [DecidableEq X]
def go (self : Built X → Option (Built X)) : Rule X → Built X → Option (Built X)
  | .whole, x => some x
  | .keep t, _ => some t
  | .unite a b, x => (go self a x).bind fun u => (go self b x).bind fun v => some (.two u v)
  | .left a, x => (go self a x).bind fun | .two u _ => some u | _ => none
  | .right a, x => (go self a x).bind fun | .two _ v => some v | _ => none
  | .same a b c d, x => (go self a x).bind fun u => (go self b x).bind fun v =>
      if sameQuale u v then go self c x else go self d x
  | .again a, x => (go self a x).bind self
def deep (p : Rule X) : Nat → Built X → Option (Built X)
  | 0, _ => none
  | n+1, x => go (deep p n) p x

theorem go_mono {s s' : Built X → Option (Built X)} (h : ∀ x v, s x = some v → s' x = some v)
    (e : Rule X) : ∀ x v, go s e x = some v → go s' e x = some v := by
  induction e with
  | whole => exact fun _ _ h => h
  | keep _ => exact fun _ _ h => h
  | unite a b ia ib =>
    intro x v; simp only [go, Option.bind_eq_some_iff]
    rintro ⟨u, hu, w, hw, k⟩; exact ⟨u, ia _ _ hu, w, ib _ _ hw, k⟩
  | left a ia =>
    intro x v; simp only [go, Option.bind_eq_some_iff]; rintro ⟨u, hu, k⟩; exact ⟨u, ia _ _ hu, k⟩
  | right a ia =>
    intro x v; simp only [go, Option.bind_eq_some_iff]; rintro ⟨u, hu, k⟩; exact ⟨u, ia _ _ hu, k⟩
  | same a b c d ia ib ic id =>
    intro x v; simp only [go, Option.bind_eq_some_iff]
    rintro ⟨u, hu, w, hw, k⟩; refine ⟨u, ia _ _ hu, w, ib _ _ hw, ?_⟩
    split at k <;> rename_i q <;> simp only [q, if_true, if_false, Bool.false_eq_true]
    · exact ic _ _ k
    · exact id _ _ k
  | again a ia =>
    intro x v; simp only [go, Option.bind_eq_some_iff]
    rintro ⟨u, hu, k⟩; exact ⟨u, ia _ _ hu, h _ _ k⟩
theorem deep_succ (p : Rule X) : ∀ n x v, deep p n x = some v → deep p (n+1) x = some v
  | 0, _, _, h => by simp [deep] at h
  | n+1, x, v, h => go_mono (deep_succ p n) p x v h
theorem deep_mono (p : Rule X) {n m : Nat} (h : n ≤ m) {x v} (k : deep p n x = some v) :
    deep p m x = some v := by
  induction h with
  | refl => exact k
  | step _ ih => exact deep_succ p _ _ _ ih
theorem run_go (p : Rule X) : ∀ n e x v, run p n e x = some v → go (deep p n) e x = some v := by
  intro n
  induction n with
  | zero => intro e x v h; simp [run] at h
  | succ n ih =>
    have ih : ∀ e x v, run p n e x = some v → go (deep p (n+1)) e x = some v :=
      fun e x v h => go_mono (deep_succ p n) e x v (ih e x v h)
    have again : ∀ x v, run p n p x = some v → deep p (n+1) x = some v := by
      intro x v h
      exact go_mono (fun _ _ k => k) p x v (by
        have := (‹∀ e x v, run p n e x = some v → go (deep p n) e x = some v› p x v h); exact this)
    intro e x v h
    cases e with
    | whole => simpa [run, go] using h
    | keep _ => simpa [run, go] using h
    | unite a b =>
      simp only [run, go, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨u, hu, w, hw, k⟩ := h; exact ⟨u, ih _ _ _ hu, w, ih _ _ _ hw, k⟩
    | left a =>
      simp only [run, go, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨u, hu, k⟩ := h; exact ⟨u, ih _ _ _ hu, k⟩
    | right a =>
      simp only [run, go, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨u, hu, k⟩ := h; exact ⟨u, ih _ _ _ hu, k⟩
    | same a b c d =>
      simp only [run, go, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨u, hu, w, hw, k⟩ := h; refine ⟨u, ih _ _ _ hu, w, ih _ _ _ hw, ?_⟩
      split at k <;> rename_i q <;> simp only [q, if_true, if_false, Bool.false_eq_true] <;>
        exact ih _ _ _ k
    | again a =>
      simp only [run, go, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨u, hu, k⟩ := h; exact ⟨u, ih _ _ _ hu, again _ _ k⟩
theorem go_runs {p : Rule X} {s : Built X → Option (Built X)}
    (hs : ∀ x v, s x = some v → Runs p p x v) (e : Rule X) :
    ∀ x v, go s e x = some v → Runs p e x v := by
  induction e with
  | whole => intro x v h; cases h; exact r_whole
  | keep _ => intro x v h; cases h; exact r_keep
  | unite a b ia ib =>
    intro x v; simp only [go, Option.bind_eq_some_iff, Option.some.injEq]
    rintro ⟨u, hu, w, hw, rfl⟩; exact r_unite (ia _ _ hu) (ib _ _ hw)
  | left a ia =>
    intro x v; simp only [go, Option.bind_eq_some_iff]
    rintro ⟨u, hu, k⟩; cases u with
    | quale _ => simp at k
    | two _ _ => cases k; exact r_left (ia _ _ hu)
  | right a ia =>
    intro x v; simp only [go, Option.bind_eq_some_iff]
    rintro ⟨u, hu, k⟩; cases u with
    | quale _ => simp at k
    | two _ _ => cases k; exact r_right (ia _ _ hu)
  | same a b c d ia ib ic id =>
    intro x v; simp only [go, Option.bind_eq_some_iff]
    rintro ⟨u, hu, w, hw, k⟩; refine r_same (ia _ _ hu) (ib _ _ hw) ?_
    split at k <;> rename_i q <;> simp only [q, if_true, if_false, Bool.false_eq_true]
    · exact ic _ _ k
    · exact id _ _ k
  | again a ia =>
    intro x v; simp only [go, Option.bind_eq_some_iff]
    rintro ⟨u, hu, k⟩; exact r_again (ia _ _ hu) (hs _ _ k)
theorem deep_runs (p : Rule X) : ∀ n x v, deep p n x = some v → Runs p p x v
  | 0, _, _, h => by simp [deep] at h
  | n+1, x, v, h => go_runs (deep_runs p n) p x v h
/-- The two ways of counting describe the same system. -/
theorem system_iff (p : Rule X) (x v : Built X) : System p x v ↔ ∃ n, deep p n x = some v :=
  ⟨fun ⟨n, h⟩ => ⟨n+1, run_go p n p x v h⟩, fun ⟨n, h⟩ => deep_runs p n x v h⟩
end

/-! ## Each part of the interpreter, as an equation -/
section
variable [DecidableEq A] [Truth A] {n : Nat} {e : B A}
local notation "L" => deep (lisp A)
abbrev st (t : Tag) (p e : B A) : B A := .two (.two (T t) p) e

theorem s_quote {d} : L (n+1) (st .quote d e) = some d := rfl
theorem s_here0 {p} : L (n+1) (st .here p (T .nil)) = some (.two (T .err) (T .unbound)) := rfl
theorem s_here {p v e} : L (n+1) (st .here p (.two v e)) = some v := rfl
theorem s_out0 {p} : L (n+1) (st .out p (T .nil)) = some (.two (T .err) (T .unbound)) := rfl
theorem s_out {p v e} : L (n+1) (st .out p (.two v e)) = L n (.two p e) := rfl
theorem s_lam {b} : L (n+1) (st .lam b e) = some (.two (T .fn) (.two b e)) := rfl
/-- A held step: `L n` at the program inside, then go on with what it gave. -/
theorem s_app {f x} : L (n+1) (st .app (.two f x) e) =
    (L n (.two f e)).bind fun r => L n (st .app1 (.two r x) e) := by
  show Option.bind (Option.bind (Option.bind _ _) _) _ = _
  cases h : L n (.two f e) <;> simp [go, h, P, E, K, ev]
theorem s_app1e {i x} : L (n+1) (st .app1 (.two (.two (T .err) i) x) e) = some (.two (T .err) i) := rfl
theorem s_app1 {v : Val A} {x} : L (n+1) (st .app1 (.two (encV v) x) e) =
    (L n (.two x e)).bind fun r => L n (st .app2 (.two (encV v) r) e) := by
  cases v <;> (show Option.bind (Option.bind (Option.bind _ _) _) _ = _
               cases h : L n (.two x e) <;> simp [go, h, P, E, K, ev, encV])
theorem s_app2e {r i} : L (n+1) (st .app2 (.two r (.two (T .err) i)) e) = some (.two (T .err) i) := rfl
theorem s_app2 {b ρ'} {w : Val A} :
    L (n+1) (st .app2 (.two (encV (.fn b ρ')) (encV w)) e) = L n (shown b (.cons w ρ')) := by
  cases w <;> rfl
theorem s_app2n {v w : Val A} (h : ∀ b ρ', v ≠ .fn b ρ') :
    L (n+1) (st .app2 (.two (encV v) (encV w)) e) = some (encR (.err (.notFn v))) := by
  cases v with
  | fn b ρ => exact absurd rfl (h b ρ)
  | atom _ => cases w <;> rfl
  | pair _ _ => cases w <;> rfl
theorem s_ite {c t} : L (n+1) (st .ite (.two c t) e) =
    (L n (.two c e)).bind fun r => L n (st .ite1 (.two r t) e) := by
  show Option.bind (Option.bind (Option.bind _ _) _) _ = _
  cases h : L n (.two c e) <;> simp [go, h, P, E, K, ev]
theorem s_ite1e {i x} : L (n+1) (st .ite1 (.two (.two (T .err) i) x) e) = some (.two (T .err) i) := rfl
theorem s_ite_yes {t f} : L (n+1) (st .ite1 (.two (encV (.atom (Truth.tt : A))) (.two t f)) e) =
    L n (.two t e) := by
  show (if sameQuale (at' Truth.tt) (at' (Truth.tt : A)) then _ else _) = _
  simp [sameQuale]; rfl
theorem s_ite_no {t f} : L (n+1) (st .ite1 (.two (encV (.atom (Truth.ff : A))) (.two t f)) e) =
    L n (.two f e) := by
  show (if sameQuale (at' Truth.ff) (at' (Truth.tt : A)) then _ else
    if sameQuale (at' Truth.ff) (at' (Truth.ff : A)) then _ else _) = _
  simp [sameQuale, (Truth.ne (A := A)).symm]; rfl
theorem s_ite_bad {v : Val A} {t f} (h : v ≠ .atom Truth.tt) (h' : v ≠ .atom Truth.ff) :
    L (n+1) (st .ite1 (.two (encV v) (.two t f)) e) = some (encR (.err (.notTruth v))) := by
  cases v with
  | atom a =>
    have k : a ≠ Truth.tt := fun k => h (by rw [k])
    have k' : a ≠ Truth.ff := fun k => h' (by rw [k])
    show (if sameQuale (at' a) (at' (Truth.tt : A)) then _ else
      if sameQuale (at' a) (at' (Truth.ff : A)) then _ else _) = _
    simp [sameQuale, k, k']; rfl
  | pair _ _ => rfl
  | fn _ _ => rfl
theorem s_un {o a} : L (n+1) (st .un (.two o a) e) =
    (L n (.two a e)).bind fun r => L n (st .un1 (.two o r) e) := by
  show Option.bind (Option.bind (Option.bind _ _) _) _ = _
  cases h : L n (.two a e) <;> simp [go, h, P, E, K, ev]
theorem s_un1e {o i} : L (n+1) (st .un1 (.two o (.two (T .err) i)) e) = some (.two (T .err) i) := rfl
theorem s_un1 {o : Un} {v : Val A} :
    L (n+1) (st .un1 (.two (T o.tag) (encV v)) e) = some (encR (o.on v)) := by
  cases o <;> cases v <;> rfl
theorem s_bin {o a b} : L (n+1) (st .bin (.two o (.two a b)) e) =
    (L n (.two a e)).bind fun r => L n (st .bin1 (.two o (.two r b)) e) := by
  show Option.bind (Option.bind (Option.bind _ _) _) _ = _
  cases h : L n (.two a e) <;> simp [go, h, P, E, K, ev]
theorem s_bin1e {o i b} : L (n+1) (st .bin1 (.two o (.two (.two (T .err) i) b)) e) =
    some (.two (T .err) i) := rfl
theorem s_bin1 {o} {v : Val A} {b} : L (n+1) (st .bin1 (.two o (.two (encV v) b)) e) =
    (L n (.two b e)).bind fun r => L n (st .bin2 (.two o (.two (encV v) r)) e) := by
  cases v <;> (show Option.bind (Option.bind (Option.bind _ _) _) _ = _
               cases h : L n (.two b e) <;> simp [go, h, P, E, K, ev, encV])
theorem s_bin2e {o r i} : L (n+1) (st .bin2 (.two o (.two r (.two (T .err) i))) e) =
    some (.two (T .err) i) := rfl
theorem s_bin2 {o : Bin} {v w : Val A} :
    L (n+1) (st .bin2 (.two (T o.tag) (.two (encV v) (encV w))) e) = some (encR (o.on v w)) := by
  cases o with
  | cons => cases v <;> cases w <;> rfl
  | eq =>
    cases v with
    | atom a => cases w with
      | atom b =>
        show (if sameQuale (at' a) (at' b) then _ else _) = _
        by_cases h : a = b <;> simp [sameQuale, h, Bin.on, truth, encR, encV] <;> rfl
      | pair _ _ => rfl
      | fn _ _ => rfl
    | pair _ _ => cases w <;> rfl
    | fn _ _ => cases w <;> rfl

/-! ## It is right -/
omit [DecidableEq A] [Truth A] in
theorem encD_eq : ∀ d : Data A, encD d = encV d.toVal
  | .atom _ => rfl
  | .pair x y => by simp [encD, encV, Data.toVal, encD_eq x, encD_eq y]
theorem var_eq : ∀ (k : Nat) (ρ : Env A) (n : Nat), k < n →
    L n (shown (.var k) ρ) = some (encR (ρ.get k))
  | _, _, 0, h => by omega
  | 0, .nil, _+1, _ => rfl
  | 0, .cons _ _, _+1, _ => rfl
  | _+1, .nil, _+1, _ => rfl
  | k+1, .cons v ρ, n+1, h => (s_out (p := encVar k)).trans (var_eq k ρ n (by omega))

theorem up {n m : Nat} {x v : B A} (k : L n x = some v) (h : n ≤ m) : L m x = some v :=
  deep_mono _ h k

omit [DecidableEq A] [Truth A] in
theorem bnd {o : Option (B A)} {f : B A → Option (B A)} {u : B A} {y : Option (B A)}
    (h : o = some u) (k : f u = y) : o.bind f = y := by rw [h]; exact k

/-- Whatever the language says, the system does. -/
theorem complete {ρ : Env A} {p : Prog A} {r : Res A} (h : Ev ρ p r) :
    ∃ n, L n (shown p ρ) = some (encR r) := by
  induction h with
  | quote => exact ⟨1, by rw [show encR _ = encV _ from rfl, ← encD_eq]; rfl⟩
  | @var ρ n => exact ⟨n+1, var_eq n ρ _ (by omega)⟩
  | lam => exact ⟨1, rfl⟩
  | app _ _ _ i1 i2 i3 =>
    obtain ⟨a, i1⟩ := i1; obtain ⟨b, i2⟩ := i2; obtain ⟨c, i3⟩ := i3
    refine ⟨a+b+c+3, s_app.trans (bnd (up i1 (by omega)) ?_)⟩
    refine s_app1.trans (bnd (up i2 (by omega)) ?_)
    exact s_app2.trans (up i3 (by omega))
  | app_e1 _ i1 =>
    obtain ⟨a, i1⟩ := i1
    refine ⟨a+2, s_app.trans (bnd (up i1 (by omega)) ?_)⟩
    rfl
  | app_e2 _ _ i1 i2 =>
    obtain ⟨a, i1⟩ := i1; obtain ⟨b, i2⟩ := i2
    refine ⟨a+b+3, s_app.trans (bnd (up i1 (by omega)) ?_)⟩
    refine s_app1.trans (bnd (up i2 (by omega)) ?_)
    rfl
  | app_no _ _ hv i1 i2 =>
    obtain ⟨a, i1⟩ := i1; obtain ⟨b, i2⟩ := i2
    refine ⟨a+b+3, s_app.trans (bnd (up i1 (by omega)) ?_)⟩
    refine s_app1.trans (bnd (up i2 (by omega)) ?_)
    exact s_app2n hv
  | ite_e _ i1 =>
    obtain ⟨a, i1⟩ := i1
    refine ⟨a+2, s_ite.trans (bnd (up i1 (by omega)) ?_)⟩
    rfl
  | ite_no _ _ i1 i2 =>
    obtain ⟨a, i1⟩ := i1; obtain ⟨b, i2⟩ := i2
    refine ⟨a+b+2, s_ite.trans (bnd (up i1 (by omega)) ?_)⟩
    exact s_ite_no.trans (up i2 (by omega))
  | ite_bad _ h h' i1 =>
    obtain ⟨a, i1⟩ := i1
    exact ⟨a+2, s_ite.trans (bnd (up i1 (by omega)) (s_ite_bad h h'))⟩
  | ite_yes _ _ i1 i2 =>
    obtain ⟨a, i1⟩ := i1; obtain ⟨b, i2⟩ := i2
    refine ⟨a+b+2, s_ite.trans (bnd (up i1 (by omega)) ?_)⟩
    exact s_ite_yes.trans (up i2 (by omega))
  | un _ i1 =>
    obtain ⟨a, i1⟩ := i1
    refine ⟨a+2, s_un.trans (bnd (up i1 (by omega)) ?_)⟩
    exact s_un1
  | un_e _ i1 =>
    obtain ⟨a, i1⟩ := i1
    refine ⟨a+2, s_un.trans (bnd (up i1 (by omega)) ?_)⟩
    rfl
  | bin _ _ i1 i2 =>
    obtain ⟨a, i1⟩ := i1; obtain ⟨b, i2⟩ := i2
    refine ⟨a+b+3, s_bin.trans (bnd (up i1 (by omega)) ?_)⟩
    refine s_bin1.trans (bnd (up i2 (by omega)) ?_)
    exact s_bin2
  | bin_e1 _ i1 =>
    obtain ⟨a, i1⟩ := i1
    refine ⟨a+2, s_bin.trans (bnd (up i1 (by omega)) ?_)⟩
    rfl
  | bin_e2 _ _ i1 i2 =>
    obtain ⟨a, i1⟩ := i1; obtain ⟨b, i2⟩ := i2
    refine ⟨a+b+3, s_bin.trans (bnd (up i1 (by omega)) ?_)⟩
    refine s_bin1.trans (bnd (up i2 (by omega)) ?_)
    rfl

/-- Whatever the system does with a program, the language says. -/
theorem sound : ∀ (n : Nat) (p : Prog A) (ρ : Env A) (u : B A), L n (shown p ρ) = some u →
    ∃ r, u = encR r ∧ Ev ρ p r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p ρ u h
  cases n with
  | zero => simp [deep] at h
  | succ n =>
  cases p with
  | quote d => cases h; exact ⟨.val d.toVal, encD_eq d, .quote⟩
  | var k =>
    refine ⟨ρ.get k, ?_, .var⟩
    exact Option.some.inj ((up h (by omega : n+1 ≤ n+k+2)).symm.trans (var_eq k ρ _ (by omega)))
  | lam b => cases h; exact ⟨.val (.fn b ρ), rfl, .lam⟩
  | app f x =>
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 (s_app.symm.trans h)
    obtain ⟨r, rfl, hf⟩ := ih n (by omega) f ρ r hr
    cases n with
    | zero => simp [deep] at h
    | succ n =>
    cases r with
    | err e => cases h; exact ⟨.err e, rfl, .app_e1 hf⟩
    | val v =>
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 (s_app1.symm.trans h)
    obtain ⟨s, rfl, hx⟩ := ih n (by omega) x ρ s hs
    cases n with
    | zero => simp [deep] at h
    | succ n =>
    cases s with
    | err e => cases h; exact ⟨.err e, rfl, .app_e2 hf hx⟩
    | val w =>
    cases v with
    | fn b ρ' =>
      obtain ⟨r, hr, hb⟩ := ih n (by omega) b (.cons w ρ') u (s_app2.symm.trans h)
      exact ⟨r, hr, .app hf hx hb⟩
    | atom a =>
      have k : ∀ b ρ', Val.atom a ≠ Val.fn b ρ' := fun _ _ h => by cases h
      exact ⟨_, (Option.some.inj ((s_app2n k).symm.trans h)).symm, .app_no hf hx k⟩
    | pair a b =>
      have k : ∀ b' ρ', Val.pair a b ≠ Val.fn b' ρ' := fun _ _ h => by cases h
      exact ⟨_, (Option.some.inj ((s_app2n k).symm.trans h)).symm, .app_no hf hx k⟩
  | ite c t e =>
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 (s_ite.symm.trans h)
    obtain ⟨r, rfl, hc⟩ := ih n (by omega) c ρ r hr
    cases n with
    | zero => simp [deep] at h
    | succ n =>
    cases r with
    | err e => cases h; exact ⟨.err e, rfl, .ite_e hc⟩
    | val v =>
    by_cases k : v = .atom Truth.ff
    · subst k
      obtain ⟨r, hr, hb⟩ := ih n (by omega) e ρ u (s_ite_no.symm.trans h)
      exact ⟨r, hr, .ite_no hc hb⟩
    · by_cases k' : v = .atom Truth.tt
      · subst k'
        obtain ⟨r, hr, hb⟩ := ih n (by omega) t ρ u (s_ite_yes.symm.trans h)
        exact ⟨r, hr, .ite_yes hc hb⟩
      · exact ⟨_, (Option.some.inj ((s_ite_bad k' k).symm.trans h)).symm, .ite_bad hc k' k⟩
  | un o a =>
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 (s_un.symm.trans h)
    obtain ⟨r, rfl, ha⟩ := ih n (by omega) a ρ r hr
    cases n with
    | zero => simp [deep] at h
    | succ n =>
    cases r with
    | err e => cases h; exact ⟨.err e, rfl, .un_e ha⟩
    | val v => exact ⟨_, (Option.some.inj (s_un1.symm.trans h)).symm, .un ha⟩
  | bin o a b =>
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 (s_bin.symm.trans h)
    obtain ⟨r, rfl, ha⟩ := ih n (by omega) a ρ r hr
    cases n with
    | zero => simp [deep] at h
    | succ n =>
    cases r with
    | err e => cases h; exact ⟨.err e, rfl, .bin_e1 ha⟩
    | val v =>
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 (s_bin1.symm.trans h)
    obtain ⟨s, rfl, hb⟩ := ih n (by omega) b ρ s hs
    cases n with
    | zero => simp [deep] at h
    | succ n =>
    cases s with
    | err e => cases h; exact ⟨.err e, rfl, .bin_e2 ha hb⟩
    | val w => exact ⟨_, (Option.some.inj (s_bin2.symm.trans h)).symm, .bin ha hb⟩
end

/-! ## Nothing is lost in writing it down -/
theorem encD_inj : ∀ {d d' : Data A}, encD d = encD d' → d = d'
  | .atom _, .atom _, h => by simp [encD] at h; rw [h]
  | .atom _, .pair _ _, h => by simp [encD] at h
  | .pair _ _, .atom _, h => by simp [encD] at h
  | .pair _ _, .pair _ _, h => by
    simp only [encD, Built.two.injEq, true_and] at h; rw [encD_inj h.1, encD_inj h.2]
theorem encVar_inj : ∀ {n m : Nat}, encVar (A := A) n = encVar m → n = m
  | 0, 0, _ => rfl
  | 0, _+1, h => by simp [encVar] at h
  | _+1, 0, h => by simp [encVar] at h
  | n+1, m+1, h => by simp only [encVar, Built.two.injEq, true_and] at h; rw [encVar_inj h]
theorem encP_inj : ∀ {p q : Prog A}, encP p = encP q → p = q := by
  intro p
  induction p with
  | quote d => intro q h; cases q with
    | quote d' => simp only [encP, Built.two.injEq, true_and] at h; rw [encD_inj h]
    | var n => cases n <;> simp [encP, encVar] at h
    | _ => simp [encP] at h
  | var n => intro q h; cases q with
    | var m => rw [encVar_inj h]
    | _ => cases n <;> simp [encP, encVar] at h
  | lam b ib => intro q h; cases q with
    | lam b' => simp only [encP, Built.two.injEq, true_and] at h; rw [ib h]
    | var n => cases n <;> simp [encP, encVar] at h
    | _ => simp [encP] at h
  | app f x i1 i2 => intro q h; cases q with
    | app f' x' => simp only [encP, Built.two.injEq, true_and] at h; rw [i1 h.1, i2 h.2]
    | var n => cases n <;> simp [encP, encVar] at h
    | _ => simp [encP] at h
  | ite c t e i1 i2 i3 => intro q h; cases q with
    | ite c' t' e' =>
      simp only [encP, Built.two.injEq, true_and] at h; rw [i1 h.1, i2 h.2.1, i3 h.2.2]
    | var n => cases n <;> simp [encP, encVar] at h
    | _ => simp [encP] at h
  | un o a i1 => intro q h; cases q with
    | un o' a' =>
      simp only [encP, Built.two.injEq, true_and] at h
      rw [i1 h.2]; cases o <;> cases o' <;> simp [Un.tag] at h ⊢
    | var n => cases n <;> simp [encP, encVar] at h
    | _ => simp [encP] at h
  | bin o a b i1 i2 => intro q h; cases q with
    | bin o' a' b' =>
      simp only [encP, Built.two.injEq, true_and] at h
      rw [i1 h.2.1, i2 h.2.2]; cases o <;> cases o' <;> simp [Bin.tag] at h ⊢
    | var n => cases n <;> simp [encP, encVar] at h
    | _ => simp [encP] at h
mutual
theorem encV_inj : ∀ {v w : Val A}, encV v = encV w → v = w
  | .atom _, .atom _, h => by simp [encV] at h; rw [h]
  | .pair _ _, .pair _ _, h => by
    simp only [encV, Built.two.injEq, true_and] at h; rw [encV_inj h.1, encV_inj h.2]
  | .fn _ _, .fn _ _, h => by
    simp only [encV, Built.two.injEq, true_and] at h; rw [encP_inj h.1, encE_inj h.2]
  | .atom _, .pair _ _, h | .atom _, .fn _ _, h | .pair _ _, .atom _, h
  | .pair _ _, .fn _ _, h | .fn _ _, .atom _, h | .fn _ _, .pair _ _, h => by simp [encV] at h
theorem encE_inj : ∀ {ρ σ : Env A}, encE ρ = encE σ → ρ = σ
  | .nil, .nil, _ => rfl
  | .cons _ _, .cons _ _, h => by
    simp only [encE, Built.two.injEq] at h; rw [encV_inj h.1, encE_inj h.2]
  | .nil, .cons _ _, h | .cons _ _, .nil, h => by simp [encE] at h
end
theorem encR_inj : ∀ {r s : Res A}, encR r = encR s → r = s
  | .val _, .val _, h => by rw [encV_inj h]
  | .val v, .err _, h => by cases v <;> simp [encR, encV] at h
  | .err _, .val v, h => by cases v <;> simp [encR, encV] at h
  | .err e, .err e', h => by
    simp only [encR, Built.two.injEq, true_and] at h
    cases e <;> cases e' <;> simp [encErr] at h ⊢ <;> exact encV_inj h

section
variable [DecidableEq A] [Truth A]

/-- **The interpreter is right.** Shown a program, the system gives a result exactly when
the language does, and the same one. So a program that runs for ever, runs for ever. -/
theorem lisp_correct (p : Prog A) (ρ : Env A) (r : Res A) :
    System (lisp A) (shown p ρ) (encR r) ↔ Ev ρ p r := by
  rw [system_iff]
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨s, k, hs⟩ := sound n p ρ _ h
    rwa [encR_inj k]
  · exact complete
/-- And it never gives anything that is not the writing of a result. -/
theorem lisp_only (p : Prog A) (ρ : Env A) (u : B A) (h : System (lisp A) (shown p ρ) u) :
    ∃ r, u = encR r ∧ Ev ρ p r := by
  obtain ⟨n, h⟩ := (system_iff ..).1 h; exact sound n p ρ u h
/-- A program has at most one result. -/
theorem Ev.one {p : Prog A} {ρ : Env A} {r s : Res A} (h : Ev ρ p r) (h' : Ev ρ p s) : r = s :=
  encR_inj (one_result ((lisp_correct p ρ r).2 h) ((lisp_correct p ρ s).2 h'))

/-- The general reader, given the interpreter's description, is the Lisp too. -/
theorem read_lisp (p : Prog A) (ρ : Env A) (r : Res A) :
    System reader (SelfDescription.shown (describe (lisp A)) (describe (lisp A)) (shown p ρ))
      (encR r) ↔ Ev ρ p r :=
  (read_back (lisp A) _ _).trans (lisp_correct p ρ r)

/-! ## McCarthy's `equal`, a program -/
def falseP : Prog A := .quote (.atom Truth.ff)
/-- `equal x y`, where variable 0 is `y`, 1 is `x`, and 2 is `equal` waiting for itself. -/
def equalBody : Prog A :=
  let x := .var 1; let y := .var 0
  let rec' (o : Un) : Prog A := .app (.app (.app (.var 2) (.var 2)) (.un o x)) (.un o y)
  .ite (.un .pairp x)
    (.ite (.un .pairp y) (.ite (rec' .car) (rec' .cdr) falseP) falseP)
    (.ite (.un .pairp y) falseP (.bin .eq x y))
def equalSelf : Prog A := .lam (.lam (.lam equalBody))
def equal : Prog A := .app equalSelf equalSelf

def Data.same : Data A → Data A → Bool
  | .atom a, .atom b => decide (a = b)
  | .pair x y, .pair x' y' => x.same x' && y.same y'
  | _, _ => false
omit [Truth A] in
theorem Data.same_iff : ∀ d d' : Data A, d.same d' = true ↔ d = d'
  | .atom _, .atom _ => by simp [Data.same]
  | .pair x y, .pair x' y' => by simp [Data.same, Data.same_iff x x', Data.same_iff y y']
  | .atom _, .pair _ _ | .pair _ _, .atom _ => by simp [Data.same]

def selfV : Val A := .fn (.lam (.lam equalBody)) .nil
def around (d d' : Data A) : Env A := .cons d'.toVal (.cons d.toVal (.cons selfV .nil))

theorem equalBody_ev : ∀ d d' : Data A, Ev (around d d') equalBody (.val (truth (d.same d'))) := by
  have v0 (d d' : Data A) : Ev (around d d') (.var 0) (.val d'.toVal) := .var
  have v1 (d d' : Data A) : Ev (around d d') (.var 1) (.val d.toVal) := .var
  have v2 (d d' : Data A) : Ev (around d d') (.var 2) (.val selfV) := .var
  have call {ρ : Env A} {a b : Prog A} {x y : Data A} {r}
      (h2 : Ev ρ (.var 2) (.val selfV)) (ha : Ev ρ a (.val x.toVal)) (hb : Ev ρ b (.val y.toVal))
      (h : Ev (around x y) equalBody r) : Ev ρ (.app (.app (.app (.var 2) (.var 2)) a) b) r :=
    .app (.app (.app h2 h2 .lam) ha .lam) hb h
  intro d
  induction d with
  | atom a => intro d'; cases d' with
    | atom b => exact .ite_no (.un (v1 _ _)) (.ite_no (.un (v0 _ _)) (.bin (v1 _ _) (v0 _ _)))
    | pair x y => exact .ite_no (.un (v1 _ _)) (.ite_yes (.un (v0 _ _)) .quote)
  | pair x y ix iy => intro d'; cases d' with
    | atom b => exact .ite_yes (.un (v1 _ _)) (.ite_no (.un (v0 _ _)) .quote)
    | pair x' y' =>
      refine .ite_yes (.un (v1 _ _)) (.ite_yes (.un (v0 _ _)) ?_)
      have first := call (v2 (.pair x y) (.pair x' y')) (.un (o := .car) (v1 _ _))
        (.un (o := .car) (v0 _ _)) (ix x')
      have second := call (v2 (.pair x y) (.pair x' y')) (.un (o := .cdr) (v1 _ _))
        (.un (o := .cdr) (v0 _ _)) (iy y')
      cases h : x.same x' with
      | true => rw [h] at first; simpa [Data.same, h] using Ev.ite_yes first second
      | false => rw [h] at first; simpa [Data.same, h] using Ev.ite_no first .quote
/-- **`equal` needs no primitive of its own.** On anything made of atoms and pairs it stops,
and says true exactly when the two are alike all the way down. -/
theorem equal_right (d d' : Data A) :
    Ev .nil (.app (.app equal (.quote d)) (.quote d')) (.val (truth (d.same d'))) :=
  .app (.app (.app .lam .lam .lam) .quote .lam) .quote (equalBody_ev d d')
/-- `eq?` of a pair with itself is not false but an error. -/
theorem eq_of_pair (d d' : Data A) :
    Ev .nil (.app (.lam (.bin .eq (.var 0) (.var 0))) (.quote (.pair d d')))
      (.err (.notAtom (Data.pair d d').toVal)) := by
  have h : Ev (.cons (Data.pair d d').toVal .nil) (.bin .eq (.var 0) (.var 0))
      (Bin.on (A := A) .eq (Data.pair d d').toVal (Data.pair d d').toVal) := .bin .var .var
  exact .app .lam .quote h
/-- A function keeps the values it was made with, wherever it is called. Here `x` is `d`
when the function is made and `d'` where it is called; it answers `d`. In the Lisp of 1960
a function was its text alone, and this kind of program could answer `d'`. -/
theorem keeps_its_own (d d' : Data A) :
    Ev .nil (.app (.lam (.app (.lam (.app (.var 1) (.quote d'))) (.quote d')))
      (.app (.lam (.lam (.var 1))) (.quote d))) (.val d.toVal) :=
  .app .lam (.app .lam .quote .lam) (.app .lam .quote (.app .var .quote .var))
end

/-- The interpreter run, not reasoned about: `equal` on two alike lists, and on two unlike. -/
instance : Truth Bool := ⟨true, false, by decide⟩
def ab (b : Bool) : Data Bool := .pair (.atom true) (.pair (.atom b) (.atom false))
example : deep (lisp Bool) 60 (shown (.app (.app equal (.quote (ab true))) (.quote (ab true))) .nil)
    = some (encR (.val (truth true))) := by kernel_rfl
example : deep (lisp Bool) 60 (shown (.app (.app equal (.quote (ab true))) (.quote (ab false))) .nil)
    = some (encR (.val (truth false))) := by kernel_rfl

#print axioms lisp_correct
#print axioms lisp_only
#print axioms read_lisp
#print axioms equal_right
#print axioms eq_of_pair
#print axioms keeps_its_own
end Kamea.Lisp
