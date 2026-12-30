import Mathlib.Tactic.Common

/-! # How small, with equals for equals?
Lambda calculus is variables, `lambda` and application. All its answers are functions, and a
function can only be called, so it has nothing to show (`nothing_to_show`). Here three forms
are added, for data: `nil`, `cons`, and `split`, which looks at data once: is it nil, or a
pair, and if so what are its parts? Six forms in all.

* `self_interprets`, `tower_correct`: it interprets itself from its own text, to any height.
* `car_is`, `cdr_is`, `pairp_is`: `car`, `cdr` and `pair?` are uses of `split`.

In `Kamea/Small/Needed.lean`:
* `equals_for_equals`, `functions_alike`: what behaves the same can be exchanged.
* `no_quoting`: so no program can turn a function into its text. Text must be given as text.
* `five_needed`: an interpreter written in it uses every form but perhaps `nil`; and without
  `nil` no program by itself gives any data at all (`nothing_to_show`).

There are no errors here: a program that goes wrong gives nothing, like one that runs for
ever. -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace Kamea.Small

inductive Data | nil | pair (x y : Data)
/-- `var n` is the variable `n` binders out. `split c n p`: if `c` is nil then `n`; if it is a
pair then `p`, where variable 1 is the first part and 0 the second. -/
inductive Prog
  | var (n : Nat) | lam (b : Prog) | app (f x : Prog)
  | nil | cons (a b : Prog) | split (c n p : Prog)
mutual
inductive Val | nil | pair (x y : Val) | fn (b : Prog) (ρ : Env)
inductive Env | nil | cons (v : Val) (ρ : Env)
end
def Data.toVal : Data → Val | .nil => .nil | .pair x y => .pair x.toVal y.toVal
def Env.get : Env → Nat → Option Val
  | .nil, _ => none | .cons v _, 0 => some v | .cons _ ρ, n+1 => ρ.get n

/-- **The language.** -/
inductive Ev : Env → Prog → Val → Prop
  | var {ρ n v} : ρ.get n = some v → Ev ρ (.var n) v
  | lam {ρ b} : Ev ρ (.lam b) (.fn b ρ)
  | app {ρ f x b σ w r} : Ev ρ f (.fn b σ) → Ev ρ x w → Ev (.cons w σ) b r → Ev ρ (.app f x) r
  | nil {ρ} : Ev ρ .nil .nil
  | cons {ρ a b x y} : Ev ρ a x → Ev ρ b y → Ev ρ (.cons a b) (.pair x y)
  | none {ρ c n p r} : Ev ρ c .nil → Ev ρ n r → Ev ρ (.split c n p) r
  | some {ρ c n p x y r} : Ev ρ c (.pair x y) → Ev (.cons y (.cons x ρ)) p r → Ev ρ (.split c n p) r
theorem Ev.one {ρ : Env} {p : Prog} {r s : Val} (h : Ev ρ p r) (k : Ev ρ p s) : r = s := by
  induction h generalizing s with
  | var e => cases k with | var e' => exact Option.some.inj (e.symm.trans e')
  | lam => cases k; rfl
  | app _ _ _ i1 i2 i3 => cases k with | app a b c => cases i1 a; cases i2 b; exact i3 c
  | nil => cases k; rfl
  | cons _ _ i1 i2 => cases k with | cons a b => rw [i1 a, i2 b]
  | none _ _ i1 i2 => cases k with | none a b => exact i2 b | some a _ => cases i1 a
  | some _ _ i1 i2 => cases k with | none a _ => cases i1 a | some a b => cases i1 a; exact i2 b

/-- The same, with a bound on the functions entered one inside the other. -/
def he (ap : Env → Prog → Val → Prop) : Env → Prog → Val → Prop
  | ρ, .var n, o => ρ.get n = some o
  | ρ, .lam b, o => o = .fn b ρ
  | ρ, .app f x, o => ∃ b σ, he ap ρ f (.fn b σ) ∧ ∃ w, he ap ρ x w ∧ ap (.cons w σ) b o
  | _, .nil, o => o = .nil
  | ρ, .cons a b, o => ∃ x y, he ap ρ a x ∧ he ap ρ b y ∧ o = .pair x y
  | ρ, .split c n p, o => (he ap ρ c .nil ∧ he ap ρ n o) ∨
      ∃ x y, he ap ρ c (.pair x y) ∧ he ap (.cons y (.cons x ρ)) p o
def HE : Nat → Env → Prog → Val → Prop | 0 => fun _ _ _ => False | n+1 => he (HE n)
theorem he_mono {ap ap' : Env → Prog → Val → Prop} (h : ∀ ρ p o, ap ρ p o → ap' ρ p o) :
    ∀ p ρ o, he ap ρ p o → he ap' ρ p o := by
  intro p
  induction p with
  | var => exact fun _ _ q => q
  | lam => exact fun _ _ q => q
  | nil => exact fun _ _ q => q
  | app f x i1 i2 => rintro ρ o ⟨b, σ, a, w, c, d⟩; exact ⟨b, σ, i1 _ _ a, w, i2 _ _ c, h _ _ _ d⟩
  | cons a b i1 i2 => rintro ρ o ⟨x, y, a, b, c⟩; exact ⟨x, y, i1 _ _ a, i2 _ _ b, c⟩
  | split c n p i1 i2 i3 =>
    rintro ρ o (⟨a, b⟩ | ⟨x, y, a, b⟩)
    · exact .inl ⟨i1 _ _ a, i2 _ _ b⟩
    · exact .inr ⟨x, y, i1 _ _ a, i3 _ _ b⟩
theorem HE_step : ∀ n ρ p o, HE n ρ p o → HE (n+1) ρ p o
  | 0, _, _, _, h => h.elim | n+1, ρ, p, o, h => he_mono (HE_step n) p ρ o h
theorem HE_mono {n m : Nat} (h : n ≤ m) {ρ p o} (q : HE n ρ p o) : HE m ρ p o := by
  induction h with | refl => exact q | step _ i => exact HE_step _ _ _ _ i
theorem HE.ev : ∀ n {ρ p o}, HE n ρ p o → Ev ρ p o := by
  intro n
  induction n with
  | zero => intro _ _ _ h; exact h.elim
  | succ n ih =>
    intro ρ p
    induction p generalizing ρ with
    | var => exact fun h => .var h
    | lam => rintro _ rfl; exact .lam
    | nil => rintro _ rfl; exact .nil
    | app f x i1 i2 => rintro o ⟨b, σ, a, w, c, d⟩; exact .app (i1 a) (i2 c) (ih d)
    | cons a b i1 i2 => rintro o ⟨x, y, a, b, rfl⟩; exact .cons (i1 a) (i2 b)
    | split c n p i1 i2 i3 =>
      rintro o (⟨a, b⟩ | ⟨x, y, a, b⟩)
      · exact .none (i1 a) (i2 b)
      · exact .some (i1 a) (i3 b)
theorem Ev.he {ρ p o} (h : Ev ρ p o) : ∃ n, HE (n+1) ρ p o := by
  induction h with
  | var e => exact ⟨0, e⟩
  | lam => exact ⟨0, rfl⟩
  | nil => exact ⟨0, rfl⟩
  | app _ _ _ i1 i2 i3 =>
    obtain ⟨a, h1⟩ := i1; obtain ⟨b, h2⟩ := i2; obtain ⟨c, h3⟩ := i3
    exact ⟨a+b+c+1, _, _, HE_mono (m := a+b+c+2) (by omega) h1, _, HE_mono (m := a+b+c+2) (by omega) h2,
      HE_mono (by omega) h3⟩
  | cons _ _ i1 i2 =>
    obtain ⟨a, h1⟩ := i1; obtain ⟨b, h2⟩ := i2
    exact ⟨a+b, _, _, HE_mono (m := a+b+1) (by omega) h1, HE_mono (m := a+b+1) (by omega) h2, rfl⟩
  | none _ _ i1 i2 =>
    obtain ⟨a, h1⟩ := i1; obtain ⟨b, h2⟩ := i2
    exact ⟨a+b, .inl ⟨HE_mono (m := a+b+1) (by omega) h1, HE_mono (m := a+b+1) (by omega) h2⟩⟩
  | some _ _ i1 i2 =>
    obtain ⟨a, h1⟩ := i1; obtain ⟨b, h2⟩ := i2
    exact ⟨a+b, .inr ⟨_, _, HE_mono (m := a+b+1) (by omega) h1, HE_mono (m := a+b+1) (by omega) h2⟩⟩

/-! ## Programs as data, and data as programs -/
/-- The names of the forms: nil, and pairs of nil. -/
def tag : Nat → Data | 0 => .nil | n+1 => .pair .nil (tag n)
def repVar : Nat → Data | 0 => .pair .nil .nil | n+1 => .pair .nil (repVar n)
def rep : Prog → Data
  | .nil => .nil
  | .var n => repVar n
  | .lam b => .pair (tag 1) (rep b)
  | .app f x => .pair (tag 2) (.pair (rep f) (rep x))
  | .cons a b => .pair (tag 3) (.pair (rep a) (rep b))
  | .split c n p => .pair (tag 4) (.pair (rep c) (.pair (rep n) (rep p)))
/-- No form is needed for quotation: data is written with `nil` and `cons`. -/
def text : Data → Prog | .nil => .nil | .pair x y => .cons (text x) (text y)
theorem text_is : ∀ (d : Data) (ρ : Env), Ev ρ (text d) d.toVal
  | .nil, _ => .nil | .pair x y, ρ => .cons (text_is x ρ) (text_is y ρ)
def closedAt : Nat → Prog → Prop
  | _, .nil => True | k, .var n => n < k | k, .lam b => closedAt (k+1) b
  | k, .app f x => closedAt k f ∧ closedAt k x | k, .cons a b => closedAt k a ∧ closedAt k b
  | k, .split c n p => closedAt k c ∧ closedAt k n ∧ closedAt (k+2) p
theorem text_closed : ∀ d k, closedAt k (text d) | .nil, _ => trivial | .pair x y, k => ⟨text_closed x k, text_closed y k⟩

/-! ## The interpreter
Its variables: 0 the program's variables, 1 the program, 2 the interpreter. Data stand for
themselves, and functions for functions. -/
def call (s p e : Prog) : Prog := .app (.app (.app s s) p) e
def lamB : Prog := call (.var 7) (.var 3) (.cons (.var 0) (.var 5))
def body : Prog :=
  .split (.var 1) .nil <|
  .split (.var 1)
    (.split (.var 0)
      (.split (.var 2) .nil (.var 1))
      (.split (.var 4) .nil (call (.var 8) (.var 4) (.var 0)))) <|
  .split (.var 0) (.lam lamB) <|
  .split (.var 0)
    (.split (.var 4) .nil (.app (call (.var 10) (.var 1) (.var 8)) (call (.var 10) (.var 0) (.var 8)))) <|
  .split (.var 0)
    (.split (.var 6) .nil (.cons (call (.var 12) (.var 1) (.var 10)) (call (.var 12) (.var 0) (.var 10)))) <|
  .split (.var 8) .nil <| .split (.var 0) .nil <|
  .split (call (.var 16) (.var 3) (.var 14)) (call (.var 16) (.var 1) (.var 14))
    (call (.var 18) (.var 2) (.cons (.var 0) (.cons (.var 1) (.var 16))))
def self : Prog := .lam (.lam (.lam body))
/-- `E` put to work on `p`. -/
def run (E p : Prog) : Prog := .app (.app E (text (rep p))) .nil
def interp (p : Prog) : Prog := run (.app self self) p
def tower : Nat → Prog → Prog | 0, p => p | n+1, p => interp (tower n p)

def selfV : Val := .fn (.lam (.lam body)) .nil
def at3 (u d : Val) : Env := .cons u (.cons d (.cons selfV .nil))
/-- Interpreting `d` with variables `u` comes to `o`. -/
def X (n : Nat) (d u o : Val) : Prop := HE n (at3 u d) body o
/-- What stands for the function with the body `b` and variables `u`. -/
def fnV (b u : Val) : Val :=
  .fn lamB (.cons .nil (.cons .nil (.cons b (.cons (.pair .nil .nil) (at3 u (.pair (.pair .nil .nil) b))))))
theorem call_eq {n : Nat} {ρ : Env} {s p e : Prog} {d u o : Val} (hs : ∀ o, he (HE n) ρ s o ↔ o = selfV)
    (hp : ∀ o, he (HE n) ρ p o ↔ o = d) (he' : ∀ o, he (HE n) ρ e o ↔ o = u) :
    he (HE n) ρ (call s p e) o ↔ X n d u o := by
  simp only [call, he, hs, hp, he', exists_eq_left]
  cases n with
  | zero => simp [HE, X]
  | succ n =>
    simp only [selfV, Val.fn.injEq, HE]
    constructor
    · rintro ⟨_, _, ⟨_, _, ⟨_, _, ⟨rfl, rfl⟩, e1⟩, e2⟩, e3⟩
      cases e1; cases e2; exact e3
    · exact fun h => ⟨_, _, ⟨_, _, ⟨_, _, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, h⟩
section
variable {n : Nat} {a b c u v w o x y : Val}
macro "sm" : tactic => `(tactic| simp [X, HE, body, he, at3, Env.get, tag, Data.toVal])
macro "lk" : tactic => `(tactic| (intro o; simp [he, at3, Env.get, eq_comm]))
theorem x_nil : X (n+1) .nil u o ↔ o = .nil := by sm
theorem x_here : X (n+1) (.pair .nil .nil) (.pair v w) o ↔ o = v := by sm; try exact eq_comm
theorem x_out : X (n+1) (.pair .nil (.pair a b)) (.pair v w) o ↔ X n (.pair a b) w o := by
  sm; exact call_eq (by lk) (by lk) (by lk)
theorem x_lam : X (n+1) (.pair (tag 1).toVal b) u o ↔ o = fnV b u := by sm; try rfl
theorem x_app : X (n+1) (.pair (tag 2).toVal (.pair a b)) u o ↔
    ∃ g σ, X n a u (.fn g σ) ∧ ∃ w, X n b u w ∧ HE n (.cons w σ) g o := by
  sm
  refine exists_congr fun g => exists_congr fun σ => and_congr (call_eq (by lk) (by lk) (by lk)) ?_
  exact exists_congr fun w => and_congr (call_eq (by lk) (by lk) (by lk)) Iff.rfl
theorem x_cons : X (n+1) (.pair (tag 3).toVal (.pair a b)) u o ↔
    ∃ x y, X n a u x ∧ X n b u y ∧ o = .pair x y := by
  sm
  exact exists_congr fun x => and_congr (call_eq (by lk) (by lk) (by lk))
    (exists_congr fun y => and_congr (call_eq (by lk) (by lk) (by lk)) Iff.rfl)
theorem x_split : X (n+1) (.pair (tag 4).toVal (.pair c (.pair a b))) u o ↔
    (X n c u .nil ∧ X n a u o) ∨ ∃ x y, X n c u (.pair x y) ∧ X n b (.pair y (.pair x u)) o := by
  sm
  refine or_congr (and_congr (call_eq (by lk) (by lk) (by lk)) (call_eq (by lk) (by lk) (by lk))) ?_
  exact exists_congr fun x => exists_congr fun y => and_congr (call_eq (by lk) (by lk) (by lk))
    (call_eq (by lk) (by lk) (by lk))
/-- Calling what stands for a function is interpreting its body. -/
theorem x_fn {b u : Val} {g σ} (e : fnV b u = .fn g σ) : HE (n+1) (.cons w σ) g o ↔ X n b (.pair w u) o := by
  cases e; exact call_eq (by lk) (by lk) (by lk)
end

/-! ## It is right -/
def Env.len : Env → Nat | .nil => 0 | .cons _ ρ => ρ.len + 1
mutual
/-- The second stands for the first. -/
inductive VR : Val → Val → Prop
  | nil : VR .nil .nil
  | pair {x y x' y'} : VR x x' → VR y y' → VR (.pair x y) (.pair x' y')
  | fn {b ρ u} : ER ρ u → closedAt (ρ.len+1) b → VR (.fn b ρ) (fnV (rep b).toVal u)
inductive ER : Env → Val → Prop
  | nil : ER .nil .nil
  | cons {v w ρ u} : VR v w → ER ρ u → ER (.cons v ρ) (.pair w u)
end
theorem VR.data : ∀ d : Data, VR d.toVal d.toVal | .nil => .nil | .pair x y => .pair (data x) (data y)
theorem VR.data_l : ∀ {d : Data} {w}, VR d.toVal w → w = d.toVal
  | .nil, _, .nil => rfl | .pair _ _, _, .pair a b => by rw [VR.data_l a, VR.data_l b]; rfl
theorem VR.data_r : ∀ {d : Data} {v}, VR v d.toVal → v = d.toVal := by
  intro d; induction d with
  | nil => intro v h; generalize e : Data.nil.toVal = u at h; cases h <;> first | rfl | cases e
  | pair x y i j =>
    intro v h; generalize e : (Data.pair x y).toVal = u at h
    cases h with
    | pair a b => cases e; rw [i a, j b]
    | _ => cases e
theorem x_var : ∀ (i : Nat) (ρ : Env) (u : Val), ER ρ u → i < ρ.len →
    ∃ v w, ρ.get i = some v ∧ VR v w ∧ ∀ n, ∀ o, (X (n+i+1) (repVar i).toVal u o ↔ o = w)
  | 0, _, _, .cons a _, _ => ⟨_, _, rfl, a, fun n o => x_here⟩
  | i+1, _, _, .cons _ b, h => by
    obtain ⟨v, w, e, r, k⟩ := x_var i _ _ b (by simpa [Env.len] using h)
    refine ⟨v, w, e, r, fun n o => ?_⟩
    cases i <;> exact (x_out).trans (k n o)
theorem X.mono {n m : Nat} (h : n ≤ m) {d u o} (q : X n d u o) : X m d u o := HE_mono h q
theorem complete {ρ p r} (h : Ev ρ p r) : ∀ u, ER ρ u → closedAt ρ.len p → ∃ n r', X n (rep p).toVal u r' ∧ VR r r' := by
  induction h with
  | @var ρ i v e =>
    intro u hu hc
    obtain ⟨v', w, e', a, k⟩ := x_var i ρ u hu hc
    cases e.symm.trans e'
    exact ⟨_, w, (k 0 w).2 rfl, a⟩
  | lam => exact fun u hu hc => ⟨1, _, x_lam.2 rfl, .fn hu hc⟩
  | nil => exact fun u _ _ => ⟨1, _, x_nil.2 rfl, .nil⟩
  | app _ _ _ i1 i2 i3 =>
    intro u hu hc
    obtain ⟨n1, g, h1, s1⟩ := i1 u hu hc.1
    obtain ⟨n2, w, h2, s2⟩ := i2 u hu hc.2
    generalize e : Val.fn _ _ = f at s1
    cases s1 with
    | nil => cases e
    | pair => cases e
    | fn hσ hb =>
    cases e
    obtain ⟨n3, r', h3, s3⟩ := i3 _ (.cons s2 hσ) hb
    exact ⟨n1+n2+n3+2, r', x_app.2 ⟨_, _, h1.mono (by omega), w, h2.mono (by omega),
      (x_fn (n := n1+n2+n3) rfl).2 (h3.mono (by omega))⟩, s3⟩
  | cons _ _ i1 i2 =>
    intro u hu hc
    obtain ⟨n1, x, h1, s1⟩ := i1 u hu hc.1
    obtain ⟨n2, y, h2, s2⟩ := i2 u hu hc.2
    exact ⟨n1+n2+1, _, x_cons.2 ⟨x, y, h1.mono (by omega), h2.mono (by omega), rfl⟩, .pair s1 s2⟩
  | none _ _ i1 i2 =>
    intro u hu hc
    obtain ⟨n1, x, h1, s1⟩ := i1 u hu hc.1
    obtain ⟨n2, y, h2, s2⟩ := i2 u hu hc.2.1
    cases s1
    exact ⟨n1+n2+1, y, x_split.2 (.inl ⟨h1.mono (by omega), h2.mono (by omega)⟩), s2⟩
  | some _ _ i1 i2 =>
    intro u hu hc
    obtain ⟨n1, x, h1, s1⟩ := i1 u hu hc.1
    cases s1 with | pair a b =>
    obtain ⟨n2, y, h2, s2⟩ := i2 _ (.cons b (.cons a hu)) hc.2.2
    exact ⟨n1+n2+1, y, x_split.2 (.inr ⟨_, _, h1.mono (by omega), h2.mono (by omega)⟩), s2⟩
theorem sound : ∀ n p ρ u r', ER ρ u → closedAt ρ.len p → X n (rep p).toVal u r' → ∃ r, Ev ρ p r ∧ VR r r' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro p ρ u r' hu hc h
  cases n with
  | zero => exact h.elim
  | succ n =>
  cases p with
  | var i =>
    obtain ⟨v, w, e, a, k⟩ := x_var i ρ u hu hc
    exact ⟨v, .var e, (k (n+1) r').1 (h.mono (by omega)) ▸ a⟩
  | lam b => exact ⟨_, .lam, x_lam.1 h ▸ .fn hu hc⟩
  | nil => exact ⟨_, .nil, x_nil.1 h ▸ .nil⟩
  | app f x =>
    obtain ⟨g, σ, h1, w, h2, h3⟩ := x_app.1 h
    obtain ⟨vf, e1, s1⟩ := ih n (by omega) f ρ u _ hu hc.1 h1
    obtain ⟨vx, e2, s2⟩ := ih n (by omega) x ρ u _ hu hc.2 h2
    generalize e : Val.fn g σ = z at s1
    cases s1 with
    | nil => cases e
    | pair => cases e
    | fn hσ hb =>
    cases n with
    | zero => exact h3.elim
    | succ n =>
    obtain ⟨r, e3, s3⟩ := ih n (by omega) _ _ _ r' (.cons s2 hσ) hb ((x_fn e.symm).1 h3)
    exact ⟨r, .app e1 e2 e3, s3⟩
  | cons a b =>
    obtain ⟨x, y, h1, h2, rfl⟩ := x_cons.1 h
    obtain ⟨vx, e1, s1⟩ := ih n (by omega) a ρ u _ hu hc.1 h1
    obtain ⟨vy, e2, s2⟩ := ih n (by omega) b ρ u _ hu hc.2 h2
    exact ⟨_, .cons e1 e2, .pair s1 s2⟩
  | split c m p =>
    rcases x_split.1 h with ⟨h1, h2⟩ | ⟨x, y, h1, h2⟩
    · obtain ⟨v, e1, s1⟩ := ih n (by omega) c ρ u _ hu hc.1 h1
      cases VR.data_r (d := .nil) s1
      obtain ⟨r, e2, s2⟩ := ih n (by omega) m ρ u _ hu hc.2.1 h2
      exact ⟨r, .none e1 e2, s2⟩
    · obtain ⟨v, e1, s1⟩ := ih n (by omega) c ρ u _ hu hc.1 h1
      generalize e : Val.pair x y = z at s1
      cases s1 with
      | nil => cases e
      | fn => cases e
      | pair a b =>
      cases e
      obtain ⟨r, e2, s2⟩ := ih n (by omega) p _ _ _ (.cons b (.cons a hu)) hc.2.2 h2
      exact ⟨r, .some e1 e2, s2⟩

/-- An interpreter: given a closed program as data, it gives the same data. -/
def Interprets (E : Prog) : Prop :=
  ∀ (p : Prog) (d : Data), closedAt 0 p → (Ev .nil (run E p) d.toVal ↔ Ev .nil p d.toVal)
theorem interp_X {p : Prog} {r : Val} : Ev .nil (interp p) r ↔ ∃ n, X n (rep p).toVal .nil r := by
  constructor
  · intro h
    cases h with | app a b c => cases a with | app a1 b1 c1 => cases a1 with | app a2 b2 c2 =>
    cases b; cases a2; cases b2; cases c2; cases c1
    cases b1.one (text_is _ _)
    obtain ⟨n, h⟩ := c.he; exact ⟨n+1, h⟩
  · rintro ⟨n, h⟩
    exact .app (.app (.app .lam .lam .lam) (text_is _ _) .lam) .nil (HE.ev n h)
/-- **The language interprets itself.** -/
theorem self_interprets : Interprets (.app self self) := by
  intro p d hc
  refine interp_X.trans ⟨?_, ?_⟩
  · rintro ⟨n, h⟩; obtain ⟨r, a, b⟩ := sound n p .nil _ _ .nil hc h; rwa [b.data_r] at a
  · intro h; obtain ⟨n, r, a, b⟩ := complete h .nil .nil hc; rw [b.data_l] at a; exact ⟨n, a⟩
theorem interp_closed (p : Prog) : closedAt 0 (interp p) :=
  ⟨⟨by simp [self, body, lamB, call, closedAt], text_closed _ _⟩, trivial⟩
/-- **And so to any height.** -/
theorem tower_correct {p : Prog} (hc : closedAt 0 p) (d : Data) :
    ∀ n, Ev .nil (tower n p) d.toVal ↔ Ev .nil p d.toVal
  | 0 => Iff.rfl
  | n+1 => (self_interprets _ d (by cases n with | zero => exact hc | succ n => exact interp_closed _)).trans
      (tower_correct hc d n)

/-! ## `car`, `cdr` and `pair?` -/
/-- Gives nothing. -/
def stuck : Prog := .app .nil .nil
theorem stuck_is {ρ r} : ¬ Ev ρ stuck r := by intro h; cases h with | app a _ _ => cases a
def car (p : Prog) : Prog := .split p stuck (.var 1)
def cdr (p : Prog) : Prog := .split p stuck (.var 0)
/-- True is the pair of nil and nil, false is nil. -/
def pairp (p : Prog) : Prog := .split p .nil (.cons .nil .nil)
theorem car_is {ρ p r} : Ev ρ (car p) r ↔ ∃ y, Ev ρ p (.pair r y) := by
  constructor
  · intro h; cases h with
    | none _ b => exact (stuck_is b).elim
    | some a b => cases b with | var e => cases e; exact ⟨_, a⟩
  · rintro ⟨y, h⟩; exact .some h (.var rfl)
theorem cdr_is {ρ p r} : Ev ρ (cdr p) r ↔ ∃ x, Ev ρ p (.pair x r) := by
  constructor
  · intro h; cases h with
    | none _ b => exact (stuck_is b).elim
    | some a b => cases b with | var e => cases e; exact ⟨_, a⟩
  · rintro ⟨y, h⟩; exact .some h (.var rfl)
theorem pairp_is {ρ p r} : Ev ρ (pairp p) r ↔
    (Ev ρ p .nil ∧ r = .nil) ∨ (∃ x y, Ev ρ p (.pair x y)) ∧ r = .pair .nil .nil := by
  constructor
  · intro h; cases h with
    | none a b => cases b; exact .inl ⟨a, rfl⟩
    | some a b => cases b with | cons c d => cases c; cases d; exact .inr ⟨⟨_, _, a⟩, rfl⟩
  · rintro (⟨a, rfl⟩ | ⟨⟨x, y, a⟩, rfl⟩)
    · exact .none a .nil
    · exact .some a (.cons .nil .nil)

#print axioms self_interprets
#print axioms tower_correct
end Kamea.Small
