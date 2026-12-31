import Kamea.Three.Basic

/-! # What the interpreter settles
As `Kamea/Ask/Settled.lean`, without variables. A stranger's machine shares the rules. It may
put off working out anything it is sent, or any part of it, each time as it likes; and where the
rules are silent, when something is sent to data, it may do anything at all.

* `interp_anyhow`: the interpreter is right about every program on every such machine.
* `settles`: if a program and the interpreter reading it always come to the same there, the
  machine's language is this one. `settles_applies`: there is such a machine. -/
namespace Kamea.Three
open Kamea.Ask (Data)
/-- Values, with some put off: `later w k a b` is `w` where `k`, `a`, `b` were in the places. -/
inductive Lv | nil | pair (x y : Lv) | box (k : Lv) (c : Cmd) | out | wrong | later (w : Exp) (k a b : Lv)
structure LSt where
  kept : Lv
  left : Lv
  right : Lv
/-- What may be put for an expression. -/
inductive Had : LSt → Exp → Lv → Prop
  | later {s w} : Had s w (.later w s.kept s.left s.right)
  | kept {s} : Had s .kept s.kept
  | left {s} : Had s .left s.left
  | right {s} : Had s .right s.right
  | nil {s} : Had s .nil .nil
  | cons {s a b x y} : Had s a x → Had s b y → Had s (.cons a b) (.pair x y)
  | close {s e c k} : Had s e k → Had s (.close e c) (.box k c)
/-- Working it out, as far as seeing what kind of thing it is. -/
inductive Seen : Lv → Lv → Prop
  | nil : Seen .nil .nil
  | pair {x y} : Seen (.pair x y) (.pair x y)
  | box {k c} : Seen (.box k c) (.box k c)
  | out : Seen .out .out
  | wrong : Seen .wrong .wrong
  | later {w k a b v s} : Had ⟨k, a, b⟩ w v → Seen v s → Seen (.later w k a b) s
/-- Where the language is silent. -/
inductive Silent : LSt → Cmd → Prop
  | nil {s f x v} : Had s f v → Seen v .nil → Silent s (.send f x)
  | pair {s f x v a b} : Had s f v → Seen v (.pair a b) → Silent s (.send f x)
/-- How it comes out. -/
inductive End | done (l : Lv) | wrong
/-- What the machine does in the silent cases. -/
abbrev Wild := LSt → Cmd → End → Prop
/-- The three closed things. -/
inductive Shut : Lv → Prop | box {k c} : Shut (.box k c) | out : Shut .out | wrong : Shut .wrong
/-- The stranger's machine. -/
inductive Ev (W : Wild) : LSt → Cmd → End → Prop
  | send {s f x v k c a r} : Had s f v → Seen v (.box k c) → Had s x a → Ev W ⟨k, a, .nil⟩ c r → Ev W s (.send f x) r
  | done {s f x v a} : Had s f v → Seen v .out → Had s x a → Ev W s (.send f x) (.done a)
  | wrong {s f x v} : Had s f v → Seen v .wrong → Ev W s (.send f x) .wrong
  | none {s w n p c v r} : Had s w v → Seen v .nil → Ev W s n r → Ev W s (.split w n p c) r
  | some {s w n p c v x y r} : Had s w v → Seen v (.pair x y) → Ev W ⟨s.kept, x, y⟩ p r → Ev W s (.split w n p c) r
  | shut {s w n p c v u r} : Had s w v → Seen v u → Shut u → Ev W s c r → Ev W s (.split w n p c) r
  | silent {s c r} : Silent s c → W s c r → Ev W s c r
/-- What data an answer is, looked at all the way down. -/
inductive Shows : Lv → Data → Prop
  | nil {v} : Seen v .nil → Shows v .nil
  | pair {v x y d e} : Seen v (.pair x y) → Shows x d → Shows y e → Shows v (.pair d e)

inductive Means : Lv → Val → Prop
  | nil : Means .nil .nil
  | pair {x y x' y'} : Means x x' → Means y y' → Means (.pair x y) (.pair x' y')
  | box {k k' c} : Means k k' → Means (.box k c) (.box k' c)
  | out : Means .out .out
  | wrong : Means .wrong .wrong
  | later {w k a b k' a' b' v} : Means k k' → Means a a' → Means b b' → look ⟨k', a', b'⟩ w = v → Means (.later w k a b) v
structure MeansS (s : LSt) (s' : St) : Prop where
  kept : Means s.kept s'.kept
  left : Means s.left s'.left
  right : Means s.right s'.right
theorem Had.means {s w l} (h : Had s w l) : ∀ {s'}, MeansS s s' → Means l (look s' w) := by
  induction h with
  | later => exact fun m => .later m.kept m.left m.right rfl
  | kept => exact fun m => m.kept
  | left => exact fun m => m.left
  | right => exact fun m => m.right
  | nil => exact fun _ => .nil
  | cons _ _ i1 i2 => exact fun m => .pair (i1 m) (i2 m)
  | close _ i => exact fun m => .box (i m)
theorem Seen.means {l s} (h : Seen l s) : ∀ {v}, Means l v → Means s v := by
  induction h with
  | later a _ i => intro v m; cases m with | later k a' b e => subst e; exact i (a.means ⟨k, a', b⟩)
  | _ => exact id
theorem Shows.means {l d} (h : Shows l d) : ∀ {v}, Means l v → v = val d := by
  induction h with
  | nil s => intro v m; cases s.means m; rfl
  | pair s _ _ i1 i2 => intro v m; cases s.means m with | pair a b => rw [i1 a, i2 b]; rfl

theorem step_box {s f x k c} (h : look s f = .box k c) : step (.send f x) s = .next c ⟨k, look s x, .nil⟩ := by
  simp [step, h]
theorem step_nil {s w n p c} (h : look s w = .nil) : step (.split w n p c) s = .next n s := by simp [step, h]
theorem step_pair {s w n p c x y} (h : look s w = .pair x y) : step (.split w n p c) s = .next p ⟨s.kept, x, y⟩ := by
  simp [step, h]
/-- What the language says of an end. -/
def Right (c : Cmd) (s : St) : End → Prop
  | .done l => ∃ v, Means l v ∧ Answers c s v
  | .wrong => Says c s
/-- It comes to where the rules are silent, and the machine can make `r` of that. -/
def Loses (W : Wild) (c : Cmd) (s : St) (r : End) : Prop := (∃ n, go n c s = .silent) ∧ ∃ t d, W t d r
theorem back' {W c s c' s' r} (e : step c s = .next c' s') :
    Right c' s' r ∨ Loses W c' s' r → Right c s r ∨ Loses W c s r := by
  have t : To c s c' s' := ⟨0, by simp [go, e]⟩
  rintro (h | ⟨⟨n, h⟩, q⟩)
  · cases r with
    | done l => obtain ⟨v, m, a⟩ := h; exact .inl ⟨v, m, t.answers.2 a⟩
    | wrong => exact .inl (t.says h)
  · exact .inr ⟨⟨n+1, by simp only [go, e]; exact h⟩, q⟩
/-- However the machine goes about it, what comes is what the language says, unless the program
comes to where the rules are silent. -/
theorem Ev.right {W s c r} (h : Ev W s c r) : ∀ {s'}, MeansS s s' → Right c s' r ∨ Loses W c s' r := by
  induction h with
  | @send s f x v k c a r hf b hx _ i =>
    intro s' m
    have q := b.means (hf.means m)
    generalize e : look s' f = g at q
    cases q with | box mk => exact back' (step_box e) (i ⟨mk, hx.means m, .nil⟩)
  | @done s f x v a hf b hx =>
    intro s' m
    have q := b.means (hf.means m)
    generalize e : look s' f = g at q
    cases q; exact .inl ⟨_, hx.means m, 1, by simp [go, step, e]⟩
  | @wrong s f x v hf b =>
    intro s' m
    have q := b.means (hf.means m)
    generalize e : look s' f = g at q
    cases q; exact .inl ⟨1, by simp [go, step, e]⟩
  | @none s w n p c v r hw b _ i =>
    intro s' m
    have q := b.means (hw.means m)
    generalize e : look s' w = g at q
    cases q; exact back' (step_nil e) (i m)
  | @some s w n p c v x y r hw b _ i =>
    intro s' m
    have q := b.means (hw.means m)
    generalize e : look s' w = g at q
    cases q with | pair mx my => exact back' (step_pair e) (i ⟨m.kept, mx, my⟩)
  | @shut s w n p c v u r hw b k _ i =>
    intro s' m
    have q := b.means (hw.means m)
    generalize e : look s' w = g at q
    have t : step (.split w n p c) s' = .next c s' := by cases k <;> cases q <;> simp [step, e]
    exact back' t (i m)
  | silent h w =>
    intro s' m
    refine .inr ⟨⟨1, ?_⟩, _, _, w⟩
    cases h with
    | nil a b =>
      have q := b.means (a.means m)
      generalize e : look s' _ = g at q
      cases q; simp [go, step, e]
    | pair a b =>
      have q := b.means (a.means m)
      generalize e : look s' _ = g at q
      cases q; simp [go, step, e]

/-! The machine may also put nothing off, and then it does what the language does. -/
def Val.now : Val → Lv
  | .nil => .nil | .pair x y => .pair x.now y.now | .box k c => .box k.now c | .out => .out | .wrong => .wrong
def St.now (s : St) : LSt := ⟨s.kept.now, s.left.now, s.right.now⟩
theorem now_had (s : St) : ∀ w : Exp, Had s.now w (look s w).now
  | .kept => .kept | .left => .left | .right => .right | .nil => .nil
  | .cons a b => .cons (now_had s a) (now_had s b) | .close e _ => .close (now_had s e)
theorem now_seen : ∀ v : Val, Seen v.now v.now
  | .nil => .nil | .pair _ _ => .pair | .box _ _ => .box | .out => .out | .wrong => .wrong
/-- An end of the language, as an end there, if where the rules are silent the machine does `q`. -/
def ended (q : Option End) : Out → Option End
  | .done v => some (.done v.now) | .wrong => some .wrong | .silent => q | _ => none
theorem now_ev {W : Wild} {q} (hq : ∀ r, q = some r → ∀ s c, W s c r) :
    ∀ (n : Nat) {c s r}, ended q (go n c s) = some r → Ev W s.now c r
  | 0, _, _, _, h => by cases h
  | n+1, .send f x, s, r, h => by
    have a := now_had s f
    simp only [go, step] at h
    generalize look s f = g at a h
    cases g with
    | nil => exact .silent (.nil a .nil) (hq r h _ _)
    | pair => exact .silent (.pair a .pair) (hq r h _ _)
    | out => cases h; exact .done a .out (now_had s x)
    | wrong => cases h; exact .wrong a .wrong
    | box k c => exact .send a .box (now_had s x) (now_ev hq n (s := ⟨k, look s x, .nil⟩) h)
  | n+1, .split w a b c, s, r, h => by
    have q := now_had s w
    simp only [go, step] at h
    generalize look s w = g at q h
    cases g with
    | nil => exact .none q .nil (now_ev hq n h)
    | pair x y => exact .some q .pair (now_ev hq n (s := ⟨s.kept, x, y⟩) h)
    | out => exact .shut q .out .out (now_ev hq n h)
    | wrong => exact .shut q .wrong .wrong (now_ev hq n h)
    | box => exact .shut q .box .box (now_ev hq n h)
theorem now_shows : ∀ d : Data, Shows (val d).now d
  | .nil => .nil .nil | .pair x y => .pair .pair (now_shows x) (now_shows y)

/-- A program by itself, on the machine. -/
abbrev askedL : LSt := ⟨.nil, .out, .wrong⟩
theorem hereL : MeansS askedL asked := ⟨.nil, .out, .wrong⟩
/-- Its answers in data, whether it can go wrong, whether it can end. -/
def Gives (W : Wild) (p : Cmd) (d : Data) : Prop := ∃ l, Ev W askedL p (.done l) ∧ Shows l d
def Fails (W : Wild) (p : Cmd) : Prop := Ev W askedL p .wrong
def Stops (W : Wild) (p : Cmd) : Prop := ∃ r, Ev W askedL p r
/-- The machine and the language agree about `p`, when it is run there as `q`. -/
structure Agrees (W : Wild) (q p : Cmd) : Prop where
  answers : ∀ d, Gives W q d ↔ Answers p asked (val d)
  wrong : Fails W q ↔ Wrong p asked
  ends : Stops W q ↔ Ends p asked
/-- They agree if the program never comes to where the rules are silent, or if there the
machine always goes wrong. -/
theorem agree (W : Wild) {p : Cmd} (h : (∀ n, go n p asked ≠ .silent) ∨ W = fun _ _ r => r = .wrong) : Agrees W p p := by
  -- what a silent end is worth
  obtain ⟨q, hq, hs⟩ : ∃ q : Option End, (∀ r, q = some r → ∀ s c, W s c r) ∧
      ((∀ n, go n p asked ≠ .silent) ∨ q = some .wrong) := by
    rcases h with h | rfl
    · exact ⟨none, fun _ e => (by cases e), .inl h⟩
    · exact ⟨some .wrong, fun _ e _ _ => (by cases e; rfl), .inr rfl⟩
  have lose : ∀ {r}, Loses W p asked r → r = .wrong ∧ Wrong p asked := by
    rintro r ⟨⟨n, a⟩, _, _, w⟩
    rcases h with h | rfl
    · exact absurd a (h n)
    · exact ⟨w, n, .inr a⟩
  refine ⟨fun d => ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨l, e, s⟩
    rcases e.right hereL with ⟨v, m, a⟩ | b
    · rwa [s.means m] at a
    · cases (lose b).1
  · rintro ⟨n, a⟩; exact ⟨_, now_ev (s := asked) hq n (by rw [a]; rfl), now_shows d⟩
  · intro e
    rcases e.right hereL with ⟨n, a⟩ | b
    · exact ⟨n, .inl a⟩
    · exact (lose b).2
  · rintro ⟨n, a | a⟩
    · exact now_ev (s := asked) hq n (by rw [a]; rfl)
    · exact now_ev (s := asked) hq n (by rw [a]; exact hs.resolve_left fun h => h n a)
  · rintro ⟨r, e⟩
    rcases e.right hereL with b | b
    · cases r with
      | done l => obtain ⟨v, _, n, a⟩ := b; exact ⟨n, by simp [a]⟩
      | wrong => obtain ⟨n, a⟩ := b; exact ⟨n, by simp [a]⟩
    · obtain ⟨n, a | a⟩ := (lose b).2 <;> exact ⟨n, by simp [a]⟩
  · rintro ⟨n, a⟩
    cases g : go n p asked with
    | next c s => exact absurd g (a _ _)
    | silent => exact ⟨_, now_ev (s := asked) hq n (by rw [g]; exact hs.resolve_left fun h => h n g)⟩
    | done v => exact ⟨_, now_ev (s := asked) hq n (by rw [g]; rfl)⟩
    | wrong => exact ⟨_, now_ev (s := asked) hq n (by rw [g]; rfl)⟩

/-- **The interpreter is right about every program, on every such machine.** -/
theorem interp_anyhow (W : Wild) (p : Cmd) : Agrees W (interp p) p :=
  have h := agree W (.inl (never_silent p))
  ⟨fun d => (h.answers d).trans (self_interprets p d), h.wrong.trans (same_wrong p), h.ends.trans (same_end p)⟩
/-- And at any height above none. -/
theorem tower_anyhow (W : Wild) (p : Cmd) (n : Nat) : Agrees W (tower (n+1) p) p :=
  have h := interp_anyhow W (tower n p)
  ⟨fun d => (h.answers d).trans (tower_correct p d n), h.wrong.trans (tower_wrong p n), h.ends.trans (tower_ends p n)⟩
/-- **It settles the language.** If on some machine every program comes to the same directly and
read, then that machine's language is this one, for every program, those that go wrong included. -/
theorem settles (W : Wild)
    (answers : ∀ p d, Gives W p d ↔ Gives W (interp p) d)
    (wrong : ∀ p, Fails W p ↔ Fails W (interp p))
    (ends : ∀ p, Stops W p ↔ Stops W (interp p)) (p : Cmd) : Agrees W p p :=
  have h := interp_anyhow W p
  ⟨fun d => (answers p d).trans (h.answers d), (wrong p).trans h.wrong, (ends p).trans h.ends⟩
/-- There is such a machine: the one that goes wrong wherever the rules are silent. -/
theorem settles_applies : ∃ W : Wild, (∀ p d, Gives W p d ↔ Gives W (interp p) d) ∧
    (∀ p, Fails W p ↔ Fails W (interp p)) ∧ ∀ p, Stops W p ↔ Stops W (interp p) :=
  ⟨fun _ _ r => r = .wrong, by
    have h := fun p => agree (p := p) (fun _ _ r => r = .wrong) (.inr rfl)
    have k := interp_anyhow (fun _ _ r => r = .wrong)
    exact ⟨fun p d => ((h p).answers d).trans ((k p).answers d).symm, fun p => (h p).wrong.trans (k p).wrong.symm,
      fun p => (h p).ends.trans (k p).ends.symm⟩⟩
/-- And there are others, on which the language is another. -/
theorem otherwise : ∃ (W : Wild) (p : Cmd), Wrong p asked ∧ Gives W p .nil ∧ ¬ Gives W (interp p) .nil := by
  refine ⟨fun _ _ r => r = .done .nil, .send .nil .nil, ⟨1, .inr rfl⟩, ⟨.nil, .silent (.nil .nil .nil) rfl, .nil .nil⟩, ?_⟩
  rw [(interp_anyhow _ _).answers .nil]
  rintro ⟨n, h⟩
  cases one_end h (show go 1 (.send .nil .nil) asked = .silent from rfl) (by simp) (by simp)

#print axioms interp_anyhow
#print axioms tower_anyhow
#print axioms settles
#print axioms settles_applies
#print axioms otherwise
end Kamea.Three
