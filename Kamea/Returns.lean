import Kamea.Small.Needed
import Kamea.Three.FromAsk

/-! # What the six forms promise
Every program of the six forms translates into sending, and from there into three places, with
the same answers. Something is lost all the same. In the six forms a function that is called can
do one thing with its answer: give it back where it was called, once. Translated, it is handed
whatever waits for the answer, and may pass it by, or keep it.

* `order`, `once`: in the six forms it makes no difference which of two functions is called
  first, or whether a function is called twice or once and its answer used twice. Such programs
  can be exchanged anywhere (`cannot_tell`).
* `order_shows`, `once_shows`: translated, each pair can be told apart by what is around them.
* `among_themselves`: not by anything that was itself translated from the six forms.

So the promise is kept by leaving something out of the language, not by anything its programs
do. That such translations do not keep all equalities is well known: Meyer and Riecke,
*Continuations may be unreasonable* (1988). -/
namespace Kamea.Returns
open Kamea.Small (Prog Same Ctx)
open Kamea.Ask (Data)

/-! ## In the six forms -/
/-- `(cons (f nil) (g nil))`, where `f` is variable 1 and `g` variable 0. `f` is called first. -/
def fFirst : Prog := .cons (.app (.var 1) .nil) (.app (.var 0) .nil)
/-- The same pair, but `g` is called first: `(let y (g nil) (let x (f nil) (cons x y)))`. -/
def gFirst : Prog :=
  .app (.lam (.app (.lam (.cons (.var 0) (.var 1))) (.app (.var 2) .nil))) (.app (.var 0) .nil)
/-- `(cons (f nil) (f nil))`, where `f` is variable 0. -/
def twice : Prog := .cons (.app (.var 0) .nil) (.app (.var 0) .nil)
/-- `(let x (f nil) (cons x x))`. -/
def justOnce : Prog := .app (.lam (.cons (.var 0) (.var 0))) (.app (.var 0) .nil)

/-- A call to a variable goes the same with more in front. -/
theorem call_iff {ρ : Small.Env} {n : Nat} {r} :
    Small.Ev ρ (.app (.var n) .nil) r ↔ ∃ b σ, ρ.get n = some (.fn b σ) ∧ Small.Ev (.cons .nil σ) b r := by
  constructor
  · intro h; cases h with | app a b c => cases a with | var e => cases b; exact ⟨_, _, e, c⟩
  · rintro ⟨b, σ, e, c⟩; exact .app (.var e) .nil c
theorem order : Same fFirst gFirst := by
  intro ρ r
  constructor
  · intro h
    cases h with | cons a b =>
    obtain ⟨_, _, e, c⟩ := call_iff.1 a
    exact .app .lam b (.app .lam (call_iff.2 ⟨_, _, e, c⟩) (.cons (.var rfl) (.var rfl)))
  · intro h
    cases h with | app a b c =>
    cases a
    cases c with | app a' b' c' =>
    cases a'
    obtain ⟨_, _, e, k⟩ := call_iff.1 b'
    cases c' with | cons x y =>
    cases x with | var x => cases y with | var y =>
    cases x; cases y
    exact .cons (call_iff.2 ⟨_, _, e, k⟩) b
theorem once : Same twice justOnce := by
  intro ρ r
  constructor
  · intro h
    cases h with | cons a b =>
    cases a.one b
    exact .app .lam a (.cons (.var rfl) (.var rfl))
  · intro h
    cases h with | app a b c =>
    cases a
    cases c with | cons x y =>
    cases x with | var x => cases y with | var y =>
    cases x; cases y
    exact .cons b b
/-- **No program of the six forms can tell either pair apart.** -/
theorem cannot_tell (C : Ctx) (d : Small.Data) :
    (Small.Ev .nil (C.fill fFirst) d.toVal ↔ Small.Ev .nil (C.fill gFirst) d.toVal) ∧
    (Small.Ev .nil (C.fill twice) d.toVal ↔ Small.Ev .nil (C.fill justOnce) d.toVal) :=
  ⟨Small.equals_for_equals order C d, Small.equals_for_equals once C d⟩

/-! ## Translated -/
/-- What can be put around a command: it is closed up and sent something, again and again. -/
inductive Around | here | run (c : Around) (x : Ask.Exp)
def Around.fill : Around → Ask.Cmd → Ask.Cmd
  | .here, c => c | .run a x, c => .send (.close (a.fill c)) x
/-- `p` translated, where variable 0 waits for the answer, and the variables of `p` come after. -/
def part (p : Prog) : Ask.Cmd := Ask.tr p (· + 1) 0

/-- `f` answers nil to whoever asked in the first place, and `g` answers `(nil . nil)`. Neither
gives anything back where it was called. -/
def orderTest : Around :=
  .run (.run (.run .here (.var 2)) (.close (.send (.var 2) (.cons .nil .nil)))) (.close (.send (.var 1) .nil))
/-- `f` gives back whatever waits for its answer. What comes is `(x . y)`. If `y` is closed, it
is sent nil: that goes back to where `y` was waited for, and a new pair comes. If then `x` is nil
too, both were had at one place. -/
def onceTest : Around :=
  .run (.run .here
    (.close (.split (.var 0) Ask.dead
      (.split (.var 0)
        (.split (.var 1) (.send (.var 4) .nil) Ask.dead (.send (.var 4) (.cons .nil .nil)))
        Ask.dead
        (.send (.var 0) .nil))
      Ask.dead)))
    (.close (.split (.var 0) Ask.dead (.send (.var 0) (.var 0)) Ask.dead))

/-- Two different answers. -/
def Differ (a b : Ask.Cmd) : Prop :=
  Ask.Answers a Ask.asked (Data.nil).toVal ∧ Ask.Answers b Ask.asked (Data.pair .nil .nil).toVal
theorem Differ.not_same {a b} (h : Differ a b) : ¬ ∀ d : Data, Ask.Answers a Ask.asked d.toVal ↔ Ask.Answers b Ask.asked d.toVal := by
  intro k
  obtain ⟨n, x⟩ := (k .nil).1 h.1
  obtain ⟨m, y⟩ := h.2
  cases Ask.one_end x y (by simp) (by simp)
/-- **Translated, it shows which was called first.** -/
theorem order_shows : Differ (orderTest.fill (part fFirst)) (orderTest.fill (part gFirst)) :=
  ⟨⟨60, rfl⟩, ⟨60, rfl⟩⟩
/-- **And it shows whether a function was called once or twice.** -/
theorem once_shows : Differ (onceTest.fill (part justOnce)) (onceTest.fill (part twice)) :=
  ⟨⟨60, rfl⟩, ⟨60, rfl⟩⟩

/-- It shows as well with no variables, and through the tower at any height. -/
theorem shows_below {a b} (h : Differ a b) (n : Nat) :
    ¬ ∀ d : Data, Three.Answers (Three.tower n (Three.down a)) Three.asked (Three.val d) ↔
      Three.Answers (Three.tower n (Three.down b)) Three.asked (Three.val d) := fun k =>
  h.not_same fun d => ((Three.tower_correct _ d n).trans (Three.same_answer a d)).symm.trans
    ((k d).trans ((Three.tower_correct _ d n).trans (Three.same_answer b d)))
/-- **What is translated together cannot tell**, though all of it is written in the language
below: equals in the six forms are equal in everything that came from the six forms. -/
theorem among_themselves {p q : Prog} (h : Same p q) (C : Ctx) (d : Small.Data) :
    Ask.Answers (Ask.down (C.fill p)) Ask.asked (Ask.data' d).toVal ↔
    Ask.Answers (Ask.down (C.fill q)) Ask.asked (Ask.data' d).toVal :=
  (Ask.same_answer _ d).trans ((Small.equals_for_equals h C d).trans (Ask.same_answer _ d).symm)

#print axioms cannot_tell
#print axioms order_shows
#print axioms once_shows
#print axioms shows_below
#print axioms among_themselves
end Kamea.Returns
