import Kamea.Ask.Basic

/-! # What the interpreter settles
Give programs to a stranger's machine. It shares the rules, and lexical scope. But it may put
off working out anything it is sent, or any part of it, each time as it likes; and where the
rules are silent (sending to data, a variable nobody bound) it may do anything at all.

* `interp_anyhow`: the interpreter is right about every program on every such machine: the
  same answers, wrong when the program goes wrong, and an end only if the program ends.
* `settles`: so if a program and the interpreter reading it come to the same there, always,
  then the machine's language is this one, the silent cases included.

That order makes no difference to programs written this way is Plotkin's (1975). -/
namespace Kamea.Ask
mutual
/-- Values, with some put off: `later w ρ` is `w`, not yet worked out. -/
inductive Lv | nil | pair (x y : Lv) | box (c : Cmd) (ρ : LEnv) | out | wrong | later (w : Exp) (ρ : LEnv)
inductive LEnv | nil | cons (v : Lv) (ρ : LEnv)
end
def LEnv.get : LEnv → Nat → Option Lv
  | .nil, _ => none | .cons v _, 0 => some v | .cons _ ρ, n+1 => ρ.get n
/-- A variable in it is bound by nobody. -/
inductive Loose : LEnv → Exp → Prop
  | var {ρ n} : ρ.get n = none → Loose ρ (.var n)
  | left {ρ a b} : Loose ρ a → Loose ρ (.cons a b)
  | right {ρ a b} : Loose ρ b → Loose ρ (.cons a b)
/-- What may be put for an expression. Only what has all its variables bound may be put off:
what becomes of an unbound one is for `Wild`, below, to say. -/
inductive Had : LEnv → Exp → Lv → Prop
  | later {ρ w} : ¬ Loose ρ w → Had ρ w (.later w ρ)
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
  | wrong : Seen .wrong .wrong
  | later {w ρ v s} : Had ρ w v → Seen v s → Seen (.later w ρ) s
/-- Where the language is silent. -/
inductive Silent : LEnv → Cmd → Prop
  | nil {ρ f x v} : Had ρ f v → Seen v .nil → Silent ρ (.send f x)
  | pair {ρ f x v a b} : Had ρ f v → Seen v (.pair a b) → Silent ρ (.send f x)
  | dest {ρ f x} : Loose ρ f → Silent ρ (.send f x)
  | what {ρ f x} : Loose ρ x → Silent ρ (.send f x)
  | at' {ρ w n p c} : Loose ρ w → Silent ρ (.split w n p c)
/-- How it comes out. -/
inductive End | done (l : Lv) | wrong
/-- What the machine does in the silent cases, not noticing among the rest. -/
abbrev Wild := LEnv → Cmd → End → Prop
/-- The three closed things. -/
inductive Shut : Lv → Prop | box {c ρ} : Shut (.box c ρ) | out : Shut .out | wrong : Shut .wrong
/-- The stranger's machine. -/
inductive Ev (W : Wild) : LEnv → Cmd → End → Prop
  | send {ρ f x v c σ a r} : Had ρ f v → Seen v (.box c σ) → Had ρ x a → Ev W (.cons a σ) c r → Ev W ρ (.send f x) r
  | done {ρ f x v a} : Had ρ f v → Seen v .out → Had ρ x a → Ev W ρ (.send f x) (.done a)
  | wrong {ρ f x v a} : Had ρ f v → Seen v .wrong → Had ρ x a → Ev W ρ (.send f x) .wrong
  | none {ρ w n p c v r} : Had ρ w v → Seen v .nil → Ev W ρ n r → Ev W ρ (.split w n p c) r
  | some {ρ w n p c v x y r} : Had ρ w v → Seen v (.pair x y) → Ev W (.cons y (.cons x ρ)) p r → Ev W ρ (.split w n p c) r
  | shut {ρ w n p c v s r} : Had ρ w v → Seen v s → Shut s → Ev W ρ c r → Ev W ρ (.split w n p c) r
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
  | wrong : Means .wrong .wrong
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
theorem Loose.means {ρ w} (h : Loose ρ w) : ∀ {ρ'}, MeansE ρ ρ' → look ρ' w = none := by
  induction h with
  | @var n e =>
    intro ρ' m
    rcases m.get n with ⟨a, _, h1, _⟩ | ⟨_, h2⟩
    · rw [e] at h1; cases h1
    · exact h2
  | left _ i => intro _ m; simp [look, i m]
  | right _ i => intro _ m; simp only [look, i m]; split <;> simp_all
theorem loose_of {ρ ρ'} (m : MeansE ρ ρ') : ∀ {w}, look ρ' w = none → Loose ρ w
  | .var n, h => by
    rcases m.get n with ⟨_, b, _, h2, _⟩ | ⟨h1, _⟩
    · cases (show ρ'.get n = _ from h).symm.trans h2
    · exact .var h1
  | .nil, h => by cases h
  | .close _, h => by cases h
  | .cons a b, h => by
    cases e : look ρ' a with
    | none => exact .left (loose_of m e)
    | some x => cases e' : look ρ' b with
      | none => exact .right (loose_of m e')
      | some y => simp [look, e, e'] at h
theorem Had.means {ρ w l} (h : Had ρ w l) : ∀ {ρ'}, MeansE ρ ρ' → ∃ v, look ρ' w = some v ∧ Means l v := by
  induction h with
  | @later w n =>
    intro ρ' m
    cases e : look ρ' w with
    | none => exact absurd (loose_of m e) n
    | some v => exact ⟨v, rfl, .later m e⟩
  | @var n v e =>
    intro ρ' m
    rcases m.get n with ⟨a, b, h1, h2, h3⟩ | ⟨h1, _⟩
    · cases e.symm.trans h1; exact ⟨b, h2, h3⟩
    · rw [e] at h1; cases h1
  | nil => exact fun _ => ⟨_, rfl, .nil⟩
  | cons _ _ i1 i2 =>
    intro _ m; obtain ⟨x, a, a'⟩ := i1 m; obtain ⟨y, b, b'⟩ := i2 m
    exact ⟨_, by simp [look, a, b], .pair a' b'⟩
  | close => exact fun m => ⟨_, rfl, .box m⟩
theorem Seen.means {l s} (h : Seen l s) : ∀ {v}, Means l v → Means s v := by
  induction h with
  | later a _ i =>
    intro v m; cases m with | later m e =>
    obtain ⟨v', e', m'⟩ := a.means m
    cases e.symm.trans e'; exact i m'
  | _ => exact id
theorem Shows.means {l d} (h : Shows l d) : ∀ {v}, Means l v → v = d.toVal := by
  induction h with
  | nil s => intro v m; cases s.means m; rfl
  | pair s _ _ i1 i2 => intro v m; cases s.means m with | pair a b => rw [i1 a, i2 b]; rfl

theorem step_box {ρ f x c σ v} (h : look ρ f = some (.box c σ)) (k : look ρ x = some v) :
    step (.send f x) ρ = .next c (.cons v σ) := by simp [step, h, k]
theorem step_nil {ρ w n p c} (h : look ρ w = some .nil) : step (.split w n p c) ρ = .next n ρ := by simp [step, h]
theorem step_pair {ρ w n p c x y} (h : look ρ w = some (.pair x y)) :
    step (.split w n p c) ρ = .next p (.cons y (.cons x ρ)) := by simp [step, h]
/-- It never comes to where the rules are silent. -/
def Clear (c : Cmd) (ρ : Env) : Prop := ∀ n, go n c ρ ≠ .silent
/-- What the language says of an end. -/
def Right (c : Cmd) (ρ : Env) : End → Prop
  | .done l => ∃ v, Means l v ∧ Answers c ρ v
  | .wrong => Says c ρ
/-- It comes to where the rules are silent, and the machine can make `r` of that. -/
def Loses (W : Wild) (c : Cmd) (ρ : Env) (r : End) : Prop := (∃ n, go n c ρ = .silent) ∧ ∃ σ d, W σ d r
theorem back' {W c ρ c' ρ' r} (s : step c ρ = .next c' ρ') :
    Right c' ρ' r ∨ Loses W c' ρ' r → Right c ρ r ∨ Loses W c ρ r := by
  have t : To c ρ c' ρ' := ⟨0, by simp [go, s]⟩
  rintro (h | ⟨⟨n, h⟩, q⟩)
  · cases r with
    | done l => obtain ⟨v, m, a⟩ := h; exact .inl ⟨v, m, t.answers.2 a⟩
    | wrong => exact .inl (t.says h)
  · exact .inr ⟨⟨n+1, by simp only [go, s]; exact h⟩, q⟩
/-- However the machine goes about it, what comes is what the language says, unless the program
comes to where the rules are silent. -/
theorem Ev.right {W ρ c r} (h : Ev W ρ c r) : ∀ {ρ'}, MeansE ρ ρ' → Right c ρ' r ∨ Loses W c ρ' r := by
  induction h with
  | send a b x _ i =>
    intro ρ' m
    obtain ⟨p, e1, mp⟩ := a.means m; obtain ⟨q, e2, mq⟩ := x.means m
    cases b.means mp with | box mσ => exact back' (step_box e1 e2) (i (.cons mq mσ))
  | done a b x =>
    intro ρ' m
    obtain ⟨p, e1, mp⟩ := a.means m; obtain ⟨q, e2, mq⟩ := x.means m
    cases b.means mp; exact .inl ⟨q, mq, 1, by simp [go, step, e1, e2]⟩
  | wrong a b x =>
    intro ρ' m
    obtain ⟨p, e1, mp⟩ := a.means m; obtain ⟨q, e2, mq⟩ := x.means m
    cases b.means mp; exact .inl ⟨1, by simp [go, step, e1, e2]⟩
  | none a b _ i =>
    intro ρ' m
    obtain ⟨p, e, mp⟩ := a.means m
    cases b.means mp; exact back' (step_nil e) (i m)
  | some a b _ i =>
    intro ρ' m
    obtain ⟨p, e, mp⟩ := a.means m
    cases b.means mp with | pair mx my => exact back' (step_pair e) (i (.cons my (.cons mx m)))
  | @shut ρ w a' b' c v s r a b k _ i =>
    intro ρ' m
    obtain ⟨p, e, mp⟩ := a.means m
    have q := b.means mp
    have s : step (.split w a' b' c) ρ' = .next c ρ' := by cases k <;> cases q <;> simp [step, e]
    exact back' s (i m)
  | @silent ρ c r s w =>
    intro ρ' m
    refine .inr ⟨⟨1, ?_⟩, _, _, w⟩
    cases s with
    | nil a b => obtain ⟨p, e, mp⟩ := a.means m; cases b.means mp; simp [go, step, e]
    | pair a b => obtain ⟨p, e, mp⟩ := a.means m; cases b.means mp; simp [go, step, e]
    | dest l => simp [go, step, l.means m]
    | what l => simp only [go, step, l.means m]; split <;> simp_all
    | at' l => simp [go, step, l.means m]

/-! The machine may also put nothing off, and then it does what the language does. -/
mutual
def Val.now : Val → Lv | .nil => .nil | .pair x y => .pair x.now y.now | .box c ρ => .box c ρ.now | .out => .out | .wrong => .wrong
def Env.now : Env → LEnv | .nil => .nil | .cons v ρ => .cons v.now ρ.now
end
theorem now_get : ∀ (ρ : Env) (n : Nat), ρ.now.get n = (ρ.get n).map Val.now
  | .nil, _ => rfl | .cons _ _, 0 => rfl | .cons _ ρ, n+1 => now_get ρ n
theorem now_had {ρ : Env} : ∀ {w : Exp} {v}, look ρ w = some v → Had ρ.now w v.now
  | .var n, _, h => .var (by rw [now_get, show ρ.get n = _ from h]; rfl)
  | .nil, _, h => by cases h; exact .nil
  | .cons _ _, _, h => by obtain ⟨x, y, a, b, rfl⟩ := look_cons h; exact .cons (now_had a) (now_had b)
  | .close _, _, h => by cases h; exact .close
theorem now_seen : ∀ v : Val, Seen v.now v.now | .nil => .nil | .pair _ _ => .pair | .box _ _ => .box | .out => .out | .wrong => .wrong
/-- An end of the language, as an end there. -/
def ended : Out → Option End | .done v => some (.done v.now) | .wrong => some .wrong | _ => none
theorem now_ev {W} : ∀ (n : Nat) {c ρ r}, ended (go n c ρ) = some r → Ev W ρ.now c r
  | 0, _, _, _, h => by cases h
  | n+1, .send f x, ρ, r, h => by
    simp only [go] at h
    cases e1 : look ρ f with
    | none => simp [step, e1, ended] at h
    | some a => cases e2 : look ρ x with
      | none => simp [step, e1, e2, ended] at h
      | some b =>
        cases a with
        | nil => simp [step, e1, ended] at h
        | pair => simp [step, e1, ended] at h
        | out => simp only [step, e1, e2, ended] at h; cases h; exact .done (now_had e1) .out (now_had e2)
        | wrong => simp only [step, e1, e2, ended] at h; cases h; exact .wrong (now_had e1) .wrong (now_had e2)
        | box c σ => simp only [step, e1, e2] at h; exact .send (now_had e1) .box (now_had e2) (now_ev n h)
  | n+1, .split w a b c, ρ, r, h => by
    simp only [go] at h
    cases e : look ρ w with
    | none => simp [step, e, ended] at h
    | some a =>
      cases a with
      | nil => simp only [step, e] at h; exact .none (now_had e) .nil (now_ev n h)
      | pair => simp only [step, e] at h; exact .some (now_had e) .pair (now_ev n h)
      | out => simp only [step, e] at h; exact .shut (now_had e) .out .out (now_ev n h)
      | wrong => simp only [step, e] at h; exact .shut (now_had e) .wrong .wrong (now_ev n h)
      | box => simp only [step, e] at h; exact .shut (now_had e) .box .box (now_ev n h)
mutual
theorem now_means : ∀ v : Val, Means v.now v
  | .nil => .nil | .pair x y => .pair (now_means x) (now_means y) | .box _ ρ => .box (now_meansE ρ)
  | .out => .out | .wrong => .wrong
theorem now_meansE : ∀ ρ : Env, MeansE ρ.now ρ
  | .nil => .nil | .cons v ρ => .cons (now_means v) (now_meansE ρ)
end
/-- Where the rules are silent, the machine does what it does. -/
theorem now_silent {W : Wild} {r} (w : ∀ ρ c, W ρ c r) : ∀ (n : Nat) {c ρ}, go n c ρ = .silent → Ev W ρ.now c r
  | 0, _, _, h => by cases h
  | n+1, .send f x, ρ, h => by
    simp only [go] at h
    cases e1 : look ρ f with
    | none => exact .silent (.dest (loose_of (now_meansE ρ) e1)) (w _ _)
    | some a => cases e2 : look ρ x with
      | none => exact .silent (.what (loose_of (now_meansE ρ) e2)) (w _ _)
      | some b =>
        cases a with
        | nil => exact .silent (.nil (now_had e1) .nil) (w _ _)
        | pair => exact .silent (.pair (now_had e1) .pair) (w _ _)
        | out => simp [step, e1, e2] at h
        | wrong => simp [step, e1, e2] at h
        | box c σ => simp only [step, e1, e2] at h; exact .send (now_had e1) .box (now_had e2) (now_silent w n h)
  | n+1, .split v a b c, ρ, h => by
    simp only [go] at h
    cases e : look ρ v with
    | none => exact .silent (.at' (loose_of (now_meansE ρ) e)) (w _ _)
    | some a =>
      cases a with
      | nil => simp only [step, e] at h; exact .none (now_had e) .nil (now_silent w n h)
      | pair => simp only [step, e] at h; exact .some (now_had e) .pair (now_silent w n h)
      | out => simp only [step, e] at h; exact .shut (now_had e) .out .out (now_silent w n h)
      | wrong => simp only [step, e] at h; exact .shut (now_had e) .wrong .wrong (now_silent w n h)
      | box => simp only [step, e] at h; exact .shut (now_had e) .box .box (now_silent w n h)
theorem now_shows : ∀ d : Data, Shows d.toVal.now d
  | .nil => .nil .nil | .pair x y => .pair .pair (now_shows x) (now_shows y)

/-- A program by itself, on the machine. -/
abbrev askedL : LEnv := .cons .out (.cons .wrong .nil)
/-- Its answers in data, whether it can go wrong, whether it can end. -/
def Gives (W : Wild) (p : Cmd) (d : Data) : Prop := ∃ l, Ev W askedL p (.done l) ∧ Shows l d
def Fails (W : Wild) (p : Cmd) : Prop := Ev W askedL p .wrong
def Stops (W : Wild) (p : Cmd) : Prop := ∃ r, Ev W askedL p r
/-- The machine and the language agree about `p`, when it is run there as `q`. -/
structure Agrees (W : Wild) (q p : Cmd) : Prop where
  answers : ∀ d, Gives W q d ↔ Answers p asked d.toVal
  wrong : Fails W q ↔ Wrong p asked
  ends : Stops W q ↔ Ends p asked

theorem hereL : MeansE askedL asked := .cons .out (.cons .wrong .nil)
/-- **A program that never comes to where the rules are silent is the same however it is run.** -/
theorem same_anyhow (W : Wild) {p : Cmd} (h : Clear p asked) : Agrees W p p where
  answers d := by
    constructor
    · rintro ⟨l, e, s⟩
      obtain ⟨v, m, a⟩ := (e.right hereL).resolve_right fun q => q.1.elim h
      rwa [s.means m] at a
    · rintro ⟨n, a⟩; exact ⟨_, now_ev n (by rw [a]; rfl), now_shows d⟩
  wrong := by
    constructor
    · intro e; obtain ⟨n, a⟩ := (e.right hereL).resolve_right fun q => q.1.elim h; exact ⟨n, .inl a⟩
    · rintro ⟨n, a⟩; exact now_ev n (by rw [a.resolve_right (h n)]; rfl)
  ends := by
    constructor
    · rintro ⟨r, e⟩
      have q := (e.right hereL).resolve_right fun q => q.1.elim h
      cases r with
      | done l => obtain ⟨v, _, n, a⟩ := q; exact ⟨n, by simp [a]⟩
      | wrong => obtain ⟨n, a⟩ := q; exact ⟨n, by simp [a]⟩
    · rintro ⟨n, a⟩
      cases g : go n p asked with
      | next c ρ => exact absurd g (a _ _)
      | silent => exact absurd g (h n)
      | done v => exact ⟨_, now_ev n (by rw [g]; rfl)⟩
      | wrong => exact ⟨_, now_ev n (by rw [g]; rfl)⟩

/-- **The interpreter is right about every program, on every such machine.** -/
theorem interp_anyhow (W : Wild) (p : Cmd) : Agrees W (interp p) p :=
  have h := same_anyhow W (never_silent p)
  ⟨fun d => (h.answers d).trans (self_interprets p d), h.wrong.trans (same_wrong p), h.ends.trans (same_end p)⟩
/-- And at any height above none. -/
theorem tower_anyhow (W : Wild) (p : Cmd) (n : Nat) : Agrees W (tower (n+1) p) p :=
  have h := interp_anyhow W (tower n p)
  ⟨fun d => (h.answers d).trans (tower_correct p d n), h.wrong.trans (tower_wrong p n), h.ends.trans (tower_ends p n)⟩

/-- **It settles the language.** If on some machine the interpreter is right about the machine
it runs on, every program coming to the same directly and read, then that machine's language
is this one, for every program, those that go wrong included. -/
theorem settles (W : Wild)
    (answers : ∀ p d, Gives W p d ↔ Gives W (interp p) d)
    (wrong : ∀ p, Fails W p ↔ Fails W (interp p))
    (ends : ∀ p, Stops W p ↔ Stops W (interp p)) (p : Cmd) : Agrees W p p :=
  have h := interp_anyhow W p
  ⟨fun d => (answers p d).trans (h.answers d), (wrong p).trans h.wrong, (ends p).trans h.ends⟩
/-- Such a machine there is: the one that goes wrong wherever the rules are silent. -/
theorem settled_somewhere : ∃ W : Wild, ∀ p, Agrees W p p := by
  refine ⟨fun _ _ r => r = .wrong, fun p => ⟨fun d => ?_, ?_, ?_⟩⟩
  · constructor
    · rintro ⟨l, e, s⟩
      rcases e.right hereL with ⟨v, m, a⟩ | ⟨_, _, _, q⟩
      · rwa [s.means m] at a
      · cases q
    · rintro ⟨n, a⟩; exact ⟨_, now_ev n (by rw [a]; rfl), now_shows d⟩
  · constructor
    · intro e
      rcases e.right hereL with ⟨n, a⟩ | ⟨⟨n, a⟩, _⟩
      · exact ⟨n, .inl a⟩
      · exact ⟨n, .inr a⟩
    · rintro ⟨n, a | a⟩
      · exact now_ev n (by rw [a]; rfl)
      · exact now_silent (W := fun _ _ r => r = .wrong) (r := .wrong) (fun _ _ => rfl) n a
  · constructor
    · rintro ⟨r, e⟩
      rcases e.right hereL with q | ⟨⟨n, a⟩, _⟩
      · cases r with
        | done l => obtain ⟨v, _, n, a⟩ := q; exact ⟨n, by simp [a]⟩
        | wrong => obtain ⟨n, a⟩ := q; exact ⟨n, by simp [a]⟩
      · exact ⟨n, by simp [a]⟩
    · rintro ⟨n, a⟩
      cases g : go n p asked with
      | next c ρ => exact absurd g (a _ _)
      | silent => exact ⟨.wrong, now_silent (W := fun _ _ r => r = .wrong) (r := .wrong) (fun _ _ => rfl) n g⟩
      | done v => exact ⟨_, now_ev n (by rw [g]; rfl)⟩
      | wrong => exact ⟨_, now_ev n (by rw [g]; rfl)⟩
/-- So what `settles` asks for can be had. -/
theorem settles_applies : ∃ W : Wild, (∀ p d, Gives W p d ↔ Gives W (interp p) d) ∧
    (∀ p, Fails W p ↔ Fails W (interp p)) ∧ ∀ p, Stops W p ↔ Stops W (interp p) := by
  obtain ⟨W, h⟩ := settled_somewhere
  exact ⟨W, fun p d => ((h p).answers d).trans ((interp_anyhow W p).answers d).symm,
    fun p => (h p).wrong.trans (interp_anyhow W p).wrong.symm, fun p => (h p).ends.trans (interp_anyhow W p).ends.symm⟩
/-- And there are others, on which the language is another. -/
theorem otherwise : ∃ (W : Wild) (p : Cmd), Wrong p asked ∧ Gives W p .nil ∧ ¬ Gives W (interp p) .nil := by
  refine ⟨fun _ _ r => r = .done .nil, .send .nil .nil, ⟨1, .inr rfl⟩, ⟨.nil, .silent (.nil .nil .nil) rfl, .nil .nil⟩, ?_⟩
  rw [(interp_anyhow _ _).answers .nil]
  rintro ⟨n, h⟩
  have := one_end h (show go 1 (.send .nil .nil) asked = .silent from rfl) (by simp) (by simp)
  cases this

#print axioms interp_anyhow
#print axioms tower_anyhow
#print axioms settles
#print axioms settled_somewhere
#print axioms settles_applies
#print axioms otherwise
end Kamea.Ask
