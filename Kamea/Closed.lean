import Kamea.Interface.Here
import Kamea.Lisp.Equals
import Kamea.Small.Needed
import Kamea.Trees

/-! # Where functions are closed, and where they are not
`Kamea/Interface/Here.lean` says what it is for something not to be opened from here. Here:

* `lisp_closed`, `forms_closed`: from inside the ten-form Lisp and the six forms, a function
  hides how it is written. `open_below`: the same two functions are told apart one level down.
* `no_comparing`, `Small.no_comparing`: and no program can ask whether two functions are the
  same from here. A quale can at least be compared with another at its place, and data can
  too (`data_compared`). So a function is closed, but is not had as a quale is: it can only
  be put to use.
* `trees_open`, `trees_called`: in tree calculus programs hide nothing from programs, but
  they would from anyone who could only call them. -/
namespace Kamea.Closed
open Kamea.Here

/-! ## The Lisp -/
section
open Kamea.Lisp
variable {A : Type} [DecidableEq A] [Truth A]

/-- From inside the Lisp: any program, given the thing, and the function-free value it has. -/
def lisp (A : Type) [DecidableEq A] [Truth A] : View (Val A) :=
  ⟨Prog A, Data A, fun P v d => Ev (.cons v .nil) P (.val d.toVal)⟩
/-- From one level down: any rule of the system the Lisp is interpreted in. -/
def below (A : Type) [DecidableEq A] : View (Val A) :=
  ⟨R A, B A, fun p v o => SelfDescription.System p (encV v) o⟩

omit [Truth A] in
theorem below_alike {v w : Val A} (h : (below A).Alike v w) : encV v = encV w := system_open _ _ h
theorem two_functions : ∃ b b' : Prog A, (lisp A).Alike (.fn b .nil) (.fn b' .nil) ∧
    ¬ (below A).Alike (.fn b .nil) (.fn b' .nil) := by
  have s : SameFn (A := A) (.var 0) .nil (.app (.lam (.var 0)) (.var 0)) .nil := fun w r =>
    ⟨fun h => by cases Ev.one h (.var : Ev _ _ (.val w)); exact .app .lam .var .var,
     fun h => by cases Ev.one h (.app .lam (.var : Ev _ _ (.val w)) .var); exact .var⟩
  refine ⟨_, _, fun P d => functions_alike s P d, fun h => ?_⟩
  have := below_alike h
  simp [encV, encP, encVar] at this
/-- **From inside the Lisp, how a function is written is hidden.** -/
theorem lisp_closed : (lisp A).Hides (P := Val A) id := by
  obtain ⟨b, b', h, k⟩ := two_functions (A := A)
  exact ⟨_, _, h, fun e => k (by rw [show Val.fn b .nil = .fn b' .nil from e]; exact fun _ _ => .rfl)⟩
/-- **The very same two are told apart one level down.** -/
theorem open_below : ∃ f g : Val A, (lisp A).Alike f g ∧ ∃ p o, SelfDescription.System p (encV f) o ∧
    ¬ SelfDescription.System p (encV g) o := by
  obtain ⟨b, b', h, k⟩ := two_functions (A := A)
  unfold View.Alike at k; push_neg at k
  obtain ⟨p, o, q⟩ := k
  rcases q with ⟨a, c⟩ | ⟨a, c⟩
  · exact ⟨_, _, h, p, o, a, c⟩
  · exact ⟨_, _, fun P d => (h P d).symm, p, o, c, a⟩

/-- Runs for ever, whatever the variables. -/
def Loop : Prog A := .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0)))
theorem no_end {ρ : Env A} {r : Res A} : ¬ Ev ρ Loop r := by
  have key : ∀ {ρ : Env A} {p r}, Ev ρ p r → ∀ σ τ, p = .app (.var 0) (.var 0) →
      ρ = .cons (.fn (.app (.var 0) (.var 0)) σ) τ → False := by
    intro ρ p r h
    induction h with
    | app a b c _ _ i =>
      rintro σ τ e rfl; cases e; generalize hr : Res.val _ = q at a; generalize hr' : Res.val _ = q' at b
      cases a; cases b; cases hr; cases hr'; exact i _ _ rfl rfl
    | app_e1 a => rintro σ τ e rfl; cases e; generalize hr : Res.err _ = q at a; cases a; cases hr
    | app_e2 _ a => rintro σ τ e rfl; cases e; generalize hr : Res.err _ = q at a; cases a; cases hr
    | app_no a _ n => rintro σ τ e rfl; cases e; generalize hr : Res.val _ = q at a; cases a; cases hr; exact n _ _ rfl
    | _ => intro σ τ e; cases e
  intro h
  unfold Loop at h
  cases h with
  | app a b c => cases a; cases b; exact key c _ _ rfl rfl
  | app_e1 a => cases a
  | app_e2 _ a => cases a
  | app_no a _ n => cases a; exact n _ _ rfl

/-- **No program can ask whether two functions are the same from here.** Given one that
could, a function can put the question of itself and a function that never answers, and then
do the opposite. Nothing is asked of `P` on what is not a pair of functions. -/
theorem no_comparing : ¬ ∃ P : Prog A, ∀ b ρ b' ρ',
    ((lisp A).Alike (.fn b ρ) (.fn b' ρ') → Ev (.cons (.pair (.fn b ρ) (.fn b' ρ')) .nil) P (.val (truth true))) ∧
    (¬ (lisp A).Alike (.fn b ρ) (.fn b' ρ') → Ev (.cons (.pair (.fn b ρ) (.fn b' ρ')) .nil) P (.val (truth false))) := by
  rintro ⟨P, hP⟩
  let C : Val A := .fn P .nil
  let body : Prog A := .ite (.app (.var 2) (.bin .cons (.app (.var 1) (.var 1)) (.lam Loop)))
    (.quote (.atom Truth.tt)) Loop
  let W : Val A := .fn (.lam body) (.cons C .nil)
  let σ : Env A := .cons W (.cons C .nil)
  -- the function `body` in `σ` asks about itself
  have ask : ∀ z r, Ev (.cons (.pair (.fn body σ) (.fn Loop (.cons z σ))) .nil) P (.val r) →
      Ev (.cons z σ) (.app (.var 2) (.bin .cons (.app (.var 1) (.var 1)) (.lam Loop))) (.val r) := by
    intro z r h
    exact .app (.var (n := 2)) (.bin (o := .cons) (.app (.var (n := 1)) (.var (n := 1)) .lam) .lam) h
  have never : ∀ (ρ ρ' : Env A), SameFn Loop ρ Loop ρ' := fun _ _ _ _ =>
    ⟨fun h => (no_end h).elim, fun h => (no_end h).elim⟩
  have move : ∀ z z', (lisp A).Alike (.fn body σ) (.fn Loop (.cons z σ)) →
      (lisp A).Alike (.fn body σ) (.fn Loop (.cons z' σ)) := fun z z' h P d =>
    (h P d).trans (functions_alike (never _ _) P d)
  let n : Val A := truth true
  by_cases h : (lisp A).Alike (.fn body σ) (.fn Loop (.cons n σ))
  · -- told "the same", it answers, and so is not the same
    have run : Ev (.cons n σ) body (.val (Data.atom Truth.tt).toVal) := .ite_yes (ask n _ ((hP _ _ _ _).1 h)) .quote
    have := (h (.app (.var 0) (.quote (.atom Truth.tt))) (.atom Truth.tt)).1 (.app .var .quote run)
    cases this with | app a b c =>
    generalize hr : Res.val _ = q at a; cases a; cases hr; exact no_end c
  · -- told "different", it never answers, and so is the same
    refine h fun P d => functions_alike (fun z r => ⟨fun k => ?_, fun k => (no_end k).elim⟩) P d
    have k' := ask z _ ((hP _ _ _ _).2 fun h' => h (move z n h'))
    change Ev _ (Prog.ite _ _ _) _ at k
    cases k with
    | ite_e a => cases Ev.one a k'
    | ite_no _ b => exact (no_end b).elim
    | ite_yes a _ => exact absurd (by simpa [truth] using Ev.one a k') Truth.ne
    | ite_bad a _ c => cases Ev.one a k'; exact absurd rfl c
/-- Data can be compared, all the way down. -/
theorem data_compared (d d' : Data A) :
    Ev .nil (.app (.app equal (.quote d)) (.quote d')) (.val (truth (d.same d'))) := equal_right d d'
end

/-! ## The six forms -/
namespace Small
open Kamea.Small
/-- From inside the six forms. -/
def forms : View Val := ⟨Prog, Data, fun P v d => Ev (.cons v .nil) P d.toVal⟩
theorem forms_closed : forms.Hides (P := Val) id := by
  refine ⟨.fn (.var 0) .nil, .fn (.app (.lam (.var 0)) (.var 0)) .nil, fun P d => functions_alike ?_ P d, by simp⟩
  intro w r
  constructor
  · intro h; cases h with | var e => cases e; exact .app .lam (.var rfl) (.var rfl)
  · intro h; cases h with | app a b c => cases a; cases b with | var e => cases e; cases c with | var e => cases e; exact .var rfl

def Loop : Prog := .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0)))
theorem no_end {ρ : Env} {r : Val} : ¬ Ev ρ Loop r := by
  have key : ∀ {ρ : Env} {p r}, Ev ρ p r → ∀ σ τ, p = .app (.var 0) (.var 0) →
      ρ = .cons (.fn (.app (.var 0) (.var 0)) σ) τ → False := by
    intro ρ p r h
    induction h with
    | app a b c _ _ i =>
      rintro σ τ e rfl; cases e
      cases a with | var a => cases b with | var b => cases a; cases b; exact i _ _ rfl rfl
    | _ => intro σ τ e; cases e
  intro h; unfold Loop at h
  cases h with | app a b c => cases a; cases b; exact key c _ _ rfl rfl
/-- The same for the six forms, where nil is yes and a pair is no. -/
theorem no_comparing : ¬ ∃ P : Prog, ∀ b ρ b' ρ',
    (forms.Alike (.fn b ρ) (.fn b' ρ') → Ev (.cons (.pair (.fn b ρ) (.fn b' ρ')) .nil) P .nil) ∧
    (¬ forms.Alike (.fn b ρ) (.fn b' ρ') → Ev (.cons (.pair (.fn b ρ) (.fn b' ρ')) .nil) P (.pair .nil .nil)) := by
  rintro ⟨P, hP⟩
  let C : Val := .fn P .nil
  let body : Prog := .split (.app (.var 2) (.cons (.app (.var 1) (.var 1)) (.lam Loop))) .nil Loop
  let W : Val := .fn (.lam body) (.cons C .nil)
  let σ : Env := .cons W (.cons C .nil)
  have ask : ∀ z r, Ev (.cons (.pair (.fn body σ) (.fn Loop (.cons z σ))) .nil) P r →
      Ev (.cons z σ) (.app (.var 2) (.cons (.app (.var 1) (.var 1)) (.lam Loop))) r := by
    intro z r h
    exact .app (.var rfl) (.cons (.app (.var rfl) (.var rfl) .lam) .lam) h
  have never : ∀ ρ ρ' : Env, SameFn Loop ρ Loop ρ' := fun _ _ _ _ =>
    ⟨fun h => (no_end h).elim, fun h => (no_end h).elim⟩
  by_cases h : forms.Alike (.fn body σ) (.fn Loop (.cons .nil σ))
  · have run : Ev (.cons .nil σ) body Data.nil.toVal := .none (ask .nil _ ((hP _ _ _ _).1 h)) .nil
    have := (h (.app (.var 0) .nil) .nil).1 (.app (.var rfl) .nil run)
    cases this with | app a b c => cases a with | var a => cases a; exact no_end c
  · refine h fun P d => functions_alike (fun z r => ⟨fun k => ?_, fun k => (no_end k).elim⟩) P d
    have k' := ask z _ ((hP _ _ _ _).2 fun h' => h fun P d => (h' P d).trans (functions_alike (never _ _) P d))
    change Ev _ (Prog.split _ _ _) _ at k
    cases k with
    | none a _ => cases a.one k'
    | some _ b => exact (no_end b).elim
end Small

/-! ## Tree calculus -/
section
open Kamea.Trees
/-- What programs can do with a program. -/
def programs : View Tree := ⟨Tree, Tree, fun c t r => Ap c t r⟩
/-- What can be done with it by calling it, and no other way. -/
def callers : View Tree := ⟨Tree, Tree, fun z f r => Ap f z r⟩
/-- **In tree calculus nothing is hidden from a program.** -/
theorem trees_open : programs.Open := fun _ _ h => only_itself.1 h
/-- It would be from a caller. So closed or open is not a matter of what a thing is, but of
what may be done to it from where one stands. -/
theorem trees_called : callers.Hides (P := Tree) id := by
  obtain ⟨f, g, h, c, h1, h2⟩ := same_but_told_apart
  refine ⟨f, g, h, fun e => ?_⟩
  have e : f = g := e
  rw [e] at h1; cases h1.one h2
end

#print axioms lisp_closed
#print axioms open_below
#print axioms no_comparing
#print axioms data_compared
#print axioms Small.forms_closed
#print axioms Small.no_comparing
#print axioms trees_open
#print axioms trees_called
end Kamea.Closed
