import Kamea.Send.Basic

/-! # Nothing left to choose about order
Give a program that sends to a stranger's machine. The machine may put off working out
anything it is sent, or any part of it, each time as it likes, and look at it only when it
must. And where the language is silent (looking at something closed, sending to data, a
variable nobody bound) it may do anything at all.

* `same_anyhow`: a program that does not go wrong has the same answers on every such machine.
* `interp_anyhow`: so the interpreter, given a program that does not go wrong, is right on
  every such machine.

That order does not matter to programs written this way is Plotkin's (1975, "indifference").
Of a program that does go wrong nothing is said: the interpreter goes wrong with it, and what
comes then is up to the machine. So this interpreter does not settle the silent cases. -/
namespace Kamea.Send
mutual
/-- Values, with some put off: `later w ρ` is `w`, not yet worked out. -/
inductive Lv | nil | pair (x y : Lv) | box (c : Cmd) (ρ : LEnv) | out | later (w : Exp) (ρ : LEnv)
inductive LEnv | nil | cons (v : Lv) (ρ : LEnv)
end
def LEnv.get : LEnv → Nat → Option Lv
  | .nil, _ => none | .cons v _, 0 => some v | .cons _ ρ, n+1 => ρ.get n
/-- What may be put for an expression. -/
inductive Had : LEnv → Exp → Lv → Prop
  | later {ρ w} : Had ρ w (.later w ρ)
  | var {ρ n v} : ρ.get n = some v → Had ρ (.var n) v
  | nil {ρ} : Had ρ .nil .nil
  | cons {ρ a b x y} : Had ρ a x → Had ρ b y → Had ρ (.cons a b) (.pair x y)
  | close {ρ c} : Had ρ (.close c) (.box c ρ)
/-- Working it out, as far as seeing what kind of thing it is. -/
inductive Seen : Lv → Lv → Prop
  | nil : Seen .nil .nil
  | pair {x y} : Seen (.pair x y) (.pair x y)
  | box {c ρ} : Seen (.box c ρ) (.box c ρ)
  | out : Seen .out .out
  | later {w ρ v s} : Had ρ w v → Seen v s → Seen (.later w ρ) s
/-- A variable in it is bound by nobody. -/
inductive Loose : LEnv → Exp → Prop
  | var {ρ n} : ρ.get n = none → Loose ρ (.var n)
  | left {ρ a b} : Loose ρ a → Loose ρ (.cons a b)
  | right {ρ a b} : Loose ρ b → Loose ρ (.cons a b)
/-- Where the language is silent. -/
inductive Silent : LEnv → Cmd → Prop
  | nil {ρ f x v} : Had ρ f v → Seen v .nil → Silent ρ (.send f x)
  | pair {ρ f x v a b} : Had ρ f v → Seen v (.pair a b) → Silent ρ (.send f x)
  | box {ρ w n p v c σ} : Had ρ w v → Seen v (.box c σ) → Silent ρ (.split w n p)
  | out {ρ w n p v} : Had ρ w v → Seen v .out → Silent ρ (.split w n p)
  | dest {ρ f x} : Loose ρ f → Silent ρ (.send f x)
  | what {ρ f x} : Loose ρ x → Silent ρ (.send f x)
  | at' {ρ w n p} : Loose ρ w → Silent ρ (.split w n p)
/-- What the machine does in the silent cases. -/
abbrev Wild := LEnv → Cmd → Lv → Prop
/-- The stranger's machine. -/
inductive Ev (W : Wild) : LEnv → Cmd → Lv → Prop
  | send {ρ f x v c σ a r} : Had ρ f v → Seen v (.box c σ) → Had ρ x a → Ev W (.cons a σ) c r → Ev W ρ (.send f x) r
  | done {ρ f x v a} : Had ρ f v → Seen v .out → Had ρ x a → Ev W ρ (.send f x) a
  | none {ρ w n p v r} : Had ρ w v → Seen v .nil → Ev W ρ n r → Ev W ρ (.split w n p) r
  | some {ρ w n p v x y r} : Had ρ w v → Seen v (.pair x y) → Ev W (.cons y (.cons x ρ)) p r → Ev W ρ (.split w n p) r
  | silent {ρ c r} : Silent ρ c → W ρ c r → Ev W ρ c r
/-- What data an answer is, looked at all the way down. -/
inductive Shows : Lv → Data → Prop
  | nil {v} : Seen v .nil → Shows v .nil
  | pair {v x y d e} : Seen v (.pair x y) → Shows x d → Shows y e → Shows v (.pair d e)

mutual
inductive Means : Lv → Val → Prop
  | nil : Means .nil .nil
  | pair {x y x' y'} : Means x x' → Means y y' → Means (.pair x y) (.pair x' y')
  | box {c ρ ρ'} : MeansE ρ ρ' → Means (.box c ρ) (.box c ρ')
  | out : Means .out .out
  | later {w ρ ρ' v} : MeansE ρ ρ' → look ρ' w = some v → Means (.later w ρ) v
inductive MeansE : LEnv → Env → Prop
  | nil : MeansE .nil .nil
  | cons {v v' ρ ρ'} : Means v v' → MeansE ρ ρ' → MeansE (.cons v ρ) (.cons v' ρ')
end
set_option linter.unusedVariables false in
theorem MeansE.get : ∀ {ρ ρ'} (n : Nat), MeansE ρ ρ' →
    (∃ v v', ρ.get n = some v ∧ ρ'.get n = some v' ∧ Means v v') ∨ (ρ.get n = none ∧ ρ'.get n = none)
  | _, _, n, .nil => .inr ⟨rfl, rfl⟩
  | _, _, 0, .cons a _ => .inl ⟨_, _, rfl, rfl, a⟩
  | _, _, n+1, .cons _ b => MeansE.get n b
theorem look_cons {ρ a b v} (h : look ρ (.cons a b) = some v) :
    ∃ x y, look ρ a = some x ∧ look ρ b = some y ∧ v = .pair x y := by
  simp only [look] at h
  split at h
  · next x y e e' => cases h; exact ⟨x, y, e, e', rfl⟩
  · cases h
theorem Had.means {ρ w l} (h : Had ρ w l) : ∀ {ρ' v}, MeansE ρ ρ' → look ρ' w = some v → Means l v := by
  induction h with
  | later => exact fun m e => .later m e
  | @var n v e =>
    intro ρ' v m e'
    rcases m.get n with ⟨a, b, h1, h2, h3⟩ | ⟨h1, _⟩
    · cases e.symm.trans h1; cases (show ρ'.get n = _ from e').symm.trans h2; exact h3
    · rw [e] at h1; cases h1
  | nil => intro _ _ _ e; cases e; exact .nil
  | cons _ _ i1 i2 => intro _ _ m e; obtain ⟨x, y, a, b, rfl⟩ := look_cons e; exact .pair (i1 m a) (i2 m b)
  | close => intro _ _ m e; cases e; exact .box m
theorem Seen.means {l s} (h : Seen l s) : ∀ {v}, Means l v → Means s v := by
  induction h with
  | later a _ i => intro v m; cases m with | later m e => exact i (a.means m e)
  | _ => exact id
theorem Loose.means {ρ w} (h : Loose ρ w) : ∀ {ρ'}, MeansE ρ ρ' → look ρ' w = none := by
  induction h with
  | @var n e =>
    intro ρ' m
    rcases m.get n with ⟨a, _, h1, _⟩ | ⟨_, h2⟩
    · rw [e] at h1; cases h1
    · exact h2
  | left _ i => intro _ m; simp [look, i m]
  | right _ i => intro _ m; simp only [look, i m]; split <;> simp_all
theorem Shows.means {l d} (h : Shows l d) : ∀ {v}, Means l v → v = d.toVal := by
  induction h with
  | nil s => intro v m; cases s.means m; rfl
  | pair s _ _ i1 i2 => intro v m; cases s.means m with | pair a b => rw [i1 a, i2 b]; rfl

theorem send_look {f x ρ} (h : step (.send f x) ρ ≠ .stuck) : ∃ a b, look ρ f = some a ∧ look ρ x = some b := by
  cases e : look ρ f with
  | none => simp [step, e] at h
  | some a => cases e' : look ρ x with
    | none => simp [step, e, e'] at h
    | some b => exact ⟨a, b, rfl, rfl⟩
theorem split_look {w n p ρ} (h : step (.split w n p) ρ ≠ .stuck) : ∃ a, look ρ w = some a := by
  cases e : look ρ w with
  | none => simp [step, e] at h
  | some a => exact ⟨a, rfl⟩
theorem on_send {ρ f x c σ v} (h : look ρ f = some (.box c σ)) (k : look ρ x = some v) : To (.send f x) ρ c (.cons v σ) :=
  ⟨0, by simp [go, step, h, k]⟩
theorem on_nil {ρ w n p} (h : look ρ w = some .nil) : To (.split w n p) ρ n ρ := ⟨0, by simp [go, step, h]⟩
theorem on_pair {ρ w n p x y} (h : look ρ w = some (.pair x y)) : To (.split w n p) ρ p (.cons y (.cons x ρ)) :=
  ⟨0, by simp [go, step, h]⟩
/-- However the machine goes about it, what comes is what the language says. -/
theorem Ev.right {W ρ c l} (h : Ev W ρ c l) : ∀ {ρ'}, MeansE ρ ρ' → ¬ Stuck c ρ' → ∃ v, Means l v ∧ Answers c ρ' v := by
  have ok : ∀ {c ρ}, ¬ Stuck c ρ → step c ρ ≠ .stuck := fun h e => h ⟨1, by simp [go, e]⟩
  induction h with
  | send a b x _ i =>
    intro ρ' m n
    obtain ⟨p, q, e1, e2⟩ := send_look (ok n)
    cases b.means (a.means m e1) with | box mσ =>
    have t := on_send e1 e2
    obtain ⟨v, r, s⟩ := i (.cons (x.means m e2) mσ) fun k => n (t.stuck k)
    exact ⟨v, r, t.answers.2 s⟩
  | done a b x =>
    intro ρ' m n
    obtain ⟨p, q, e1, e2⟩ := send_look (ok n)
    cases b.means (a.means m e1)
    exact ⟨q, x.means m e2, 1, by simp [go, step, e1, e2]⟩
  | none a b _ i =>
    intro ρ' m n
    obtain ⟨p, e⟩ := split_look (ok n)
    cases b.means (a.means m e)
    obtain ⟨v, r, s⟩ := i m fun k => n ((on_nil e).stuck k)
    exact ⟨v, r, (on_nil e).answers.2 s⟩
  | some a b _ i =>
    intro ρ' m n
    obtain ⟨p, e⟩ := split_look (ok n)
    cases b.means (a.means m e) with | pair mx my =>
    obtain ⟨v, r, s⟩ := i (.cons my (.cons mx m)) fun k => n ((on_pair e).stuck k)
    exact ⟨v, r, (on_pair e).answers.2 s⟩
  | silent s _ =>
    intro ρ' m n
    exfalso
    cases s with
    | nil a b =>
      obtain ⟨p, q, e1, e2⟩ := send_look (ok n); cases b.means (a.means m e1); exact ok n (by simp [step, e1])
    | pair a b =>
      obtain ⟨p, q, e1, e2⟩ := send_look (ok n); cases b.means (a.means m e1); exact ok n (by simp [step, e1])
    | box a b => obtain ⟨p, e⟩ := split_look (ok n); cases b.means (a.means m e); exact ok n (by simp [step, e])
    | out a b => obtain ⟨p, e⟩ := split_look (ok n); cases b.means (a.means m e); exact ok n (by simp [step, e])
    | dest l => obtain ⟨p, q, e1, e2⟩ := send_look (ok n); rw [l.means m] at e1; cases e1
    | what l => obtain ⟨p, q, e1, e2⟩ := send_look (ok n); rw [l.means m] at e2; cases e2
    | at' l => obtain ⟨p, e⟩ := split_look (ok n); rw [l.means m] at e; cases e

/-! The machine may also put nothing off, and then it does what the language does. -/
mutual
def Val.now : Val → Lv | .nil => .nil | .pair x y => .pair x.now y.now | .box c ρ => .box c ρ.now | .out => .out
def Env.now : Env → LEnv | .nil => .nil | .cons v ρ => .cons v.now ρ.now
end
theorem now_get : ∀ (ρ : Env) (n : Nat), ρ.now.get n = (ρ.get n).map Val.now
  | .nil, _ => rfl | .cons _ _, 0 => rfl | .cons _ ρ, n+1 => now_get ρ n
theorem now_had {ρ : Env} : ∀ {w : Exp} {v}, look ρ w = some v → Had ρ.now w v.now
  | .var n, _, h => .var (by rw [now_get, show ρ.get n = _ from h]; rfl)
  | .nil, _, h => by cases h; exact .nil
  | .cons _ _, _, h => by obtain ⟨x, y, a, b, rfl⟩ := look_cons h; exact .cons (now_had a) (now_had b)
  | .close _, _, h => by cases h; exact .close
theorem now_seen : ∀ v : Val, Seen v.now v.now | .nil => .nil | .pair _ _ => .pair | .box _ _ => .box | .out => .out
theorem now_ev {W} : ∀ (n : Nat) {c ρ v}, go n c ρ = .done v → Ev W ρ.now c v.now
  | 0, _, _, _, h => by cases h
  | n+1, .send f x, ρ, v, h => by
    simp only [go] at h
    cases e1 : look ρ f with
    | none => simp [step, e1] at h
    | some a => cases e2 : look ρ x with
      | none => simp [step, e1, e2] at h
      | some b =>
        cases a with
        | nil => simp [step, e1] at h
        | pair => simp [step, e1] at h
        | out => simp only [step, e1, e2] at h; cases h; exact .done (now_had e1) .out (now_had e2)
        | box c σ => simp only [step, e1, e2] at h; exact .send (now_had e1) .box (now_had e2) (now_ev n h)
  | n+1, .split w a b, ρ, v, h => by
    simp only [go] at h
    cases e : look ρ w with
    | none => simp [step, e] at h
    | some a =>
      cases a with
      | nil => simp only [step, e] at h; exact .none (now_had e) .nil (now_ev n h)
      | pair => simp only [step, e] at h; exact .some (now_had e) .pair (now_ev n h)
      | out => simp [step, e] at h
      | box => simp [step, e] at h
theorem now_run {W r} : ∀ (n : Nat) {c ρ c' ρ'}, go n c ρ = .next c' ρ' → Ev W ρ'.now c' r → Ev W ρ.now c r
  | 0, _, _, _, _, h, e => by cases h; exact e
  | n+1, .send f x, ρ, _, _, h, e => by
    simp only [go] at h
    cases e1 : look ρ f with
    | none => simp [step, e1] at h
    | some a => cases e2 : look ρ x with
      | none => simp [step, e1, e2] at h
      | some b =>
        cases a with
        | nil => simp [step, e1] at h
        | pair => simp [step, e1] at h
        | out => simp [step, e1, e2] at h
        | box c σ => simp only [step, e1, e2] at h; exact .send (now_had e1) .box (now_had e2) (now_run n h e)
  | n+1, .split w a b, ρ, _, _, h, e => by
    simp only [go] at h
    cases e1 : look ρ w with
    | none => simp [step, e1] at h
    | some a =>
      cases a with
      | nil => simp only [step, e1] at h; exact .none (now_had e1) .nil (now_run n h e)
      | pair => simp only [step, e1] at h; exact .some (now_had e1) .pair (now_run n h e)
      | out => simp [step, e1] at h
      | box => simp [step, e1] at h
theorem now_shows : ∀ d : Data, Shows d.toVal.now d
  | .nil => .nil .nil | .pair x y => .pair .pair (now_shows x) (now_shows y)

/-- The answers a program by itself has on the machine. -/
def Gives (W : Wild) (p : Cmd) (d : Data) : Prop := ∃ l, Ev W (.cons .out .nil) p l ∧ Shows l d
/-- **A program that does not go wrong has the same answers however it is run.** -/
theorem same_anyhow (W : Wild) {p : Cmd} (h : ¬ Stuck p asked) (d : Data) :
    Gives W p d ↔ Answers p asked d.toVal := by
  constructor
  · rintro ⟨l, e, s⟩
    obtain ⟨v, m, a⟩ := e.right (.cons .out .nil) h
    rwa [s.means m] at a
  · rintro ⟨n, a⟩; exact ⟨_, now_ev n a, now_shows d⟩
/-- **And so the interpreter is right about such a program on every such machine**, at any height. -/
theorem interp_anyhow (W : Wild) {p : Cmd} (h : ¬ Stuck p asked) (n : Nat) (d : Data) :
    Gives W (tower n p) d ↔ Answers p asked d.toVal :=
  (same_anyhow W (fun k => h ((tower_stuck p n).1 k)) d).trans (tower_correct p d n)
/-- What it does not settle: for a program that goes wrong at once, a machine that answers
nil has the interpreter answer nil too. -/
theorem silence_passes : ∃ (W : Wild) (p : Cmd), Stuck p asked ∧ Gives W p .nil ∧ Gives W (interp p) .nil := by
  refine ⟨fun _ _ l => l = .nil, .send .nil .nil, ⟨1, rfl⟩, ⟨.nil, .silent (.nil .nil .nil) rfl, .nil .nil⟩, ?_⟩
  obtain ⟨κ, h⟩ : ∃ κ, go 21 (interp (.send .nil .nil)) asked = .next (.send (.var 1) (.var 0)) (.cons .nil (.cons .nil κ)) := ⟨_, rfl⟩
  exact ⟨.nil, now_run _ h (.silent (.nil (.var rfl) .nil) rfl), .nil .nil⟩

#print axioms same_anyhow
#print axioms interp_anyhow
#print axioms silence_passes
end Kamea.Send
