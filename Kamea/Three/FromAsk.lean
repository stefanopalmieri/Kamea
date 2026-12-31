import Kamea.Three.Basic
import Kamea.Ask.FromSmall

/-! # Variables are not needed
Every program of `Kamea/Ask/`, which has variables, becomes one with three places and none. What
the variables stand for is kept as a list; variable `n` is had by walking down it `n` steps, and
what is worked out on the way is put on top of it.

* `same_answer`, `down_wrong`, `down_end`: it answers the same, goes wrong and runs for ever
  exactly when the program did.
* `tower_down`: and so do the six forms, with their answers, at any height. -/
namespace Kamea.Three
open Kamea.Ask (Data)

def dead : Cmd := .send .nil .nil
/-- `c`, once `k` is kept and `a` is on the left. -/
def put (k a : Exp) (c : Cmd) : Cmd := .send (.close k c) a
/-- Walk `n` down the list `e`, then go on with what is left of it. -/
def walk : Nat → Exp → (Exp → Cmd) → Cmd
  | 0, e, f => f e
  | n+1, e, f => .split e dead (walk n .right f) dead
/-- Work out an expression, with `m` things on top of the variables; put it on top, go on. -/
def ex : Ask.Exp → Nat → Cmd → Cmd
  | .var n, m, c => walk (m+n) .kept fun e => .split e dead (put (.cons .left .kept) .nil c) dead
  | .nil, _, c => put (.cons .nil .kept) .nil c
  | .cons a b, m, c => ex a m (ex b (m+1)
      (.split .kept dead (put .left .right (.split .left dead (put (.cons (.cons .left .kept) .right) .nil c) dead)) dead))
  | .close d, m, c => walk m .kept fun e => put (.cons (.close e (put (.cons .left .kept) .nil (co d))) .kept) .nil c
where
  /-- A command, with the variables kept and nothing on top. -/
  co : Ask.Cmd → Cmd
  | .send f x => ex f 0 (ex x 1 (.split .kept dead (put .left .right (.split .left dead (.send .left .kept) dead)) dead))
  | .split w n p c => ex w 0 (.split .kept dead (put .right .left (.split .left (co n)
      (put (.cons .right (.cons .left .kept)) .nil (co p)) (co c))) dead)
/-- A whole program: whoever asked goes on the list. -/
def down (p : Ask.Cmd) : Cmd := put (.cons .left (.cons .right .nil)) .nil (ex.co p)

mutual
/-- A value with variables behind it, and what stands for it here. -/
inductive Is : Ask.Val → Val → Prop
  | nil : Is .nil .nil
  | pair {x y x' y'} : Is x x' → Is y y' → Is (.pair x y) (.pair x' y')
  | out : Is .out .out
  | wrong : Is .wrong .wrong
  | box {d ρ e} : IsE ρ e → Is (.box d ρ) (.box e (put (.cons .left .kept) .nil (ex.co d)))
inductive IsE : Ask.Env → Val → Prop
  | nil : IsE .nil .nil
  | cons {v v' ρ e} : Is v v' → IsE ρ e → IsE (.cons v ρ) (.pair v' e)
end
theorem Is.data : ∀ {d : Data} {v v'}, Is v v' → (v = d.toVal ↔ v' = val d)
  | .nil, _, _, h => by cases h <;> simp [val, Data.toVal]
  | .pair x y, _, _, h => by
    cases h with
    | pair a b => simp [val, Data.toVal, Is.data (d := x) a, Is.data (d := y) b]
    | _ => simp [val, Data.toVal]

/-- It comes to where the rules are silent. -/
def Quiet (c : Cmd) (s : St) : Prop := ∃ n, go n c s = .silent
theorem To.quiet {c s c' s'} (h : To c s c' s') : Quiet c' s' → Quiet c s := by
  obtain ⟨n, h⟩ := h; rintro ⟨m, k⟩; exact ⟨_, (go_add h).trans k⟩
/-- No step or more. -/
def To0 (c : Cmd) (s : St) (c' : Cmd) (s' : St) : Prop := ∃ n, go n c s = .next c' s'
theorem To0.to {c s c' s' c'' s''} (h : To0 c s c' s') (k : To c' s' c'' s'') : To c s c'' s'' := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, k⟩ := k; exact ⟨n+m, by rw [Nat.add_assoc]; exact (go_add h).trans k⟩
theorem To0.quiet {c s c' s'} (h : To0 c s c' s') : Quiet c' s' → Quiet c s := by
  obtain ⟨n, h⟩ := h; rintro ⟨m, k⟩; exact ⟨_, (go_add h).trans k⟩

/-- `m` things on top of `e`. -/
inductive Top (e : Val) : Nat → Val → Prop
  | zero : Top e 0 e
  | succ {m v x} : Top e m v → Top e (m+1) (.pair x v)
theorem walk_top {E : Val} : ∀ {m v}, Top E m v → ∀ (n : Nat) (e : Exp) (f : Exp → Cmd) (s : St), look s e = v →
    ∃ e' s', To0 (walk (m+n) e f) s (walk n e' f) s' ∧ look s' e' = E ∧ s'.kept = s.kept
  | _, _, .zero, n, e, f, s, h => ⟨e, s, ⟨0, by simp [go]⟩, h, rfl⟩
  | _, _, .succ (m := m) (x := x) (v := v) t, n, e, f, s, h => by
    obtain ⟨e', s', ⟨k, a⟩, b, c⟩ := walk_top t n .right f ⟨s.kept, x, v⟩ rfl
    exact ⟨e', s', ⟨k+1, by rw [Nat.add_right_comm]; simp only [walk, go, step, h]; exact a⟩, b, c⟩
/-- Walking to a variable. -/
theorem walk_var {c : Cmd} : ∀ {ρ E}, IsE ρ E → ∀ (n : Nat) (e : Exp) (s : St), look s e = E →
    match ρ.get n with
    | some v => ∃ v' s', Is v v' ∧ To (walk n e fun e => .split e dead c dead) s c s' ∧ s'.left = v' ∧ s'.kept = s.kept
    | none => Quiet (walk n e fun e => .split e dead c dead) s
  | _, _, .nil, 0, e, s, h => ⟨2, by simp [walk, go, step, h, dead, look]⟩
  | _, _, .nil, n+1, e, s, h => ⟨2, by simp [walk, go, step, h, dead, look]⟩
  | _, _, .cons (v' := v') (e := E) a b, 0, e, s, h => ⟨v', ⟨s.kept, v', E⟩, a, ⟨0, by simp only [walk, go, step, h]⟩, rfl, rfl⟩
  | _, _, .cons (ρ := ρ) (v' := v') (e := E) a b, n+1, e, s, h => by
    have q := walk_var (c := c) b n .right ⟨s.kept, v', E⟩ rfl
    have t : To (walk (n+1) e fun e => .split e dead c dead) s (walk n .right fun e => .split e dead c dead) ⟨s.kept, v', E⟩ :=
      ⟨0, by simp only [walk, go, step, h]⟩
    simp only [Ask.Env.get]
    cases g : ρ.get n with
    | some v => rw [g] at q; obtain ⟨x, s', i, r, l, k⟩ := q; exact ⟨x, s', i, t.trans r, l, k⟩
    | none => rw [g] at q; exact t.quiet q

theorem ex_runs : ∀ (w : Ask.Exp) {ρ E} (m : Nat) (c : Cmd) (s : St), IsE ρ E → Top E m s.kept →
    match Ask.look ρ w with
    | some v => ∃ v' s', Is v v' ∧ To (ex w m c) s c s' ∧ s'.kept = .pair v' s.kept
    | none => Quiet (ex w m c) s
  | .nil, _, _, m, c, s, _, _ => ⟨_, ⟨.pair .nil s.kept, .nil, .nil⟩, .nil, ⟨0, rfl⟩, rfl⟩
  | .var n, ρ, E, m, c, s, h, t => by
    obtain ⟨e', s1, a, b, k⟩ := walk_top t n .kept (fun e => .split e dead (put (.cons .left .kept) .nil c) dead) s rfl
    have q := walk_var (c := put (.cons .left .kept) .nil c) h n e' s1 b
    simp only [Ask.look]
    cases g : ρ.get n with
    | some v =>
      rw [g] at q; obtain ⟨v', s2, i, r, l, k2⟩ := q
      exact ⟨v', ⟨.pair v' s.kept, .nil, .nil⟩, i, (a.to r).trans ⟨0, by simp [put, go, step, look, l, k2, k]⟩, rfl⟩
    | none => rw [g] at q; exact a.quiet q
  | .close d, ρ, E, m, c, s, h, t => by
    obtain ⟨e', s1, a, b, k⟩ := walk_top t 0 .kept (fun e => put (.cons (.close e (put (.cons .left .kept) .nil (ex.co d))) .kept) .nil c) s rfl
    exact ⟨_, ⟨.pair _ s.kept, .nil, .nil⟩, .box h, a.to ⟨0, by simp only [walk, put, go, step, look, b, k]⟩, rfl⟩
  | .cons x y, ρ, E, m, c, s, h, t => by
    have qx := ex_runs x m (ex y (m+1) (.split .kept dead (put .left .right (.split .left dead
      (put (.cons (.cons .left .kept) .right) .nil c) dead)) dead)) s h t
    simp only [Ask.look]
    cases gx : Ask.look ρ x with
    | none => rw [gx] at qx; exact qx
    | some v =>
      rw [gx] at qx; obtain ⟨v', s1, i1, t1, k1⟩ := qx
      have qy := ex_runs y (m+1) (.split .kept dead (put .left .right (.split .left dead
        (put (.cons (.cons .left .kept) .right) .nil c) dead)) dead) s1 h (by rw [k1]; exact .succ t)
      cases gy : Ask.look ρ y with
      | none => rw [gy] at qy; exact t1.quiet qy
      | some u =>
        rw [gy] at qy; obtain ⟨u', s2, i2, t2, k2⟩ := qy
        exact ⟨_, ⟨.pair (.pair v' u') s.kept, .nil, .nil⟩, .pair i1 i2, t1.trans (t2.trans
          ⟨3, by simp [put, go, step, look, k2, k1]⟩), rfl⟩

/-- One step of the program is some steps of its translation. -/
theorem co_sim (c : Ask.Cmd) {ρ : Ask.Env} {s : St} (h : IsE ρ s.kept) :
    match Ask.step c ρ with
    | .done v => ∃ v', Is v v' ∧ Answers (ex.co c) s v'
    | .next c' ρ' => ∃ s', IsE ρ' s'.kept ∧ To (ex.co c) s (ex.co c') s'
    | .wrong => Says (ex.co c) s
    | .silent => Quiet (ex.co c) s := by
  cases c with
  | send f x =>
    simp only [Ask.step, ex.co]
    have qf := ex_runs f 0 (ex x 1 (.split .kept dead (put .left .right (.split .left dead (.send .left .kept) dead)) dead)) s h .zero
    cases gf : Ask.look ρ f with
    | none => rw [gf] at qf; exact qf
    | some a =>
      rw [gf] at qf; obtain ⟨a', s1, i1, t1, k1⟩ := qf
      have qx := ex_runs x 1 (.split .kept dead (put .left .right (.split .left dead (.send .left .kept) dead)) dead) s1 h
        (by rw [k1]; exact .succ .zero)
      cases gx : Ask.look ρ x with
      | none => rw [gx] at qx; cases a <;> exact t1.quiet qx
      | some b =>
        rw [gx] at qx; obtain ⟨b', s2, i2, t2, k2⟩ := qx
        have t : To _ s (.send .left .kept) ⟨b', a', s.kept⟩ := t1.trans (t2.trans ⟨2, by simp [put, go, step, look, k2, k1]⟩)
        cases i1 with
        | nil => exact t.quiet ⟨1, rfl⟩
        | pair => exact t.quiet ⟨1, rfl⟩
        | wrong => exact t.says ⟨1, rfl⟩
        | out => exact ⟨b', i2, t.answers.2 ⟨1, rfl⟩⟩
        | @box d σ e he => exact ⟨⟨.pair b' e, .nil, .nil⟩, .cons i2 he, t.trans ⟨1, rfl⟩⟩
  | split w n p c =>
    simp only [Ask.step, ex.co]
    have q := ex_runs w 0 (.split .kept dead (put .right .left (.split .left (ex.co n)
      (put (.cons .right (.cons .left .kept)) .nil (ex.co p)) (ex.co c))) dead) s h .zero
    cases g : Ask.look ρ w with
    | none => rw [g] at q; exact q
    | some a =>
      rw [g] at q; obtain ⟨a', s1, i1, t1, k1⟩ := q
      have t : To _ s (.split .left (ex.co n) (put (.cons .right (.cons .left .kept)) .nil (ex.co p)) (ex.co c)) ⟨s.kept, a', .nil⟩ :=
        t1.trans ⟨1, by simp [put, go, step, look, k1]⟩
      cases i1 with
      | nil => exact ⟨⟨s.kept, _, .nil⟩, h, t.trans ⟨0, rfl⟩⟩
      | pair x y => exact ⟨⟨.pair _ (.pair _ s.kept), _, _⟩, .cons y (.cons x h), t.trans ⟨1, rfl⟩⟩
      | out => exact ⟨⟨s.kept, _, .nil⟩, h, t.trans ⟨0, rfl⟩⟩
      | wrong => exact ⟨⟨s.kept, _, .nil⟩, h, t.trans ⟨0, rfl⟩⟩
      | box => exact ⟨⟨s.kept, _, .nil⟩, h, t.trans ⟨0, rfl⟩⟩

theorem co_forth : ∀ (n : Nat) {c ρ s}, IsE ρ s.kept →
    (∀ v, Ask.go n c ρ = .done v → ∃ v', Is v v' ∧ Answers (ex.co c) s v') ∧
    (Ask.go n c ρ = .wrong → Says (ex.co c) s) ∧ (Ask.go n c ρ = .silent → Quiet (ex.co c) s)
  | 0, _, _, _, _ => ⟨fun _ h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
  | n+1, c, ρ, s, h => by
    have q := co_sim c h
    simp only [Ask.go]
    cases g : Ask.step c ρ with
    | done v => rw [g] at q; exact ⟨fun _ e => (by cases e; exact q), fun e => (by cases e), fun e => (by cases e)⟩
    | wrong => rw [g] at q; exact ⟨fun _ e => (by cases e), fun _ => q, fun e => (by cases e)⟩
    | silent => rw [g] at q; exact ⟨fun _ e => (by cases e), fun e => (by cases e), fun _ => q⟩
    | next c' ρ' =>
      rw [g] at q; obtain ⟨s', h', t⟩ := q
      have q := co_forth n (c := c') h'
      exact ⟨fun v e => let ⟨v', r, d⟩ := q.1 v e; ⟨v', r, t.answers.2 d⟩, fun e => t.says (q.2.1 e), fun e => t.quiet (q.2.2 e)⟩
theorem co_back : ∀ (n : Nat) {c ρ s o}, IsE ρ s.kept → go n (ex.co c) s = o → (∀ c' s', o ≠ .next c' s') →
    ∃ m o', Ask.go m c ρ = o' ∧ ∀ c' ρ', o' ≠ .next c' ρ' := by
  intro n
  induction n using Nat.strongRecOn with | ind n ih =>
  intro c ρ s o h g no
  have q := co_sim c h
  cases gs : Ask.step c ρ with
  | done v => exact ⟨1, _, by simp only [Ask.go, gs]; rfl, by simp⟩
  | wrong => exact ⟨1, _, by simp only [Ask.go, gs]; rfl, by simp⟩
  | silent => exact ⟨1, _, by simp only [Ask.go, gs]; rfl, by simp⟩
  | next c' ρ' =>
    rw [gs] at q; obtain ⟨s', h', m, t⟩ := q
    have : m+1 ≤ n := by
      by_contra q
      have := go_stop (m := m+1-n) g no
      rw [Nat.add_sub_of_le (by omega), t] at this
      exact no _ _ this.symm
    have g' : go (n-(m+1)) (ex.co c') s' = o := by rw [← go_add t, Nat.add_sub_of_le this, g]
    obtain ⟨l, o', x, y⟩ := ih _ (by omega) h' g' no
    exact ⟨l+1, o', by simp only [Ask.go, gs]; exact x, y⟩

abbrev begun : St := ⟨.pair .out (.pair .wrong .nil), .nil, .nil⟩
theorem down_begins (p : Ask.Cmd) : To (down p) asked (ex.co p) begun := ⟨0, rfl⟩
theorem begun_is : IsE Ask.asked begun.kept := .cons .out (.cons .wrong .nil)
/-- However the translation ends, the program ends, and in the same way. -/
theorem down_ends {p : Ask.Cmd} {n : Nat} {o} (h : go n (down p) asked = o) (no : ∀ c' s', o ≠ .next c' s') :
    (∃ m v v', Ask.go m p Ask.asked = .done v ∧ Is v v' ∧ o = .done v') ∨
    (∃ m, Ask.go m p Ask.asked = .wrong ∧ o = .wrong) ∨ ∃ m, Ask.go m p Ask.asked = .silent ∧ o = .silent := by
  obtain ⟨i, t⟩ := down_begins p
  have h : go n (ex.co p) begun = o := by rw [← go_add t, Nat.add_comm]; exact go_stop h no
  obtain ⟨m, o', g, no'⟩ := co_back n begun_is h no
  have q := co_forth m (c := p) begun_is
  cases o' with
  | next => exact absurd rfl (no' _ _)
  | done v => obtain ⟨v', r, l, a⟩ := q.1 v g; exact .inl ⟨m, v, v', g, r, one_end h a no (by simp)⟩
  | wrong => obtain ⟨l, a⟩ := q.2.1 g; exact .inr (.inl ⟨m, g, one_end h a no (by simp)⟩)
  | silent => obtain ⟨l, a⟩ := q.2.2 g; exact .inr (.inr ⟨m, g, one_end h a no (by simp)⟩)

/-- **The same answers, without variables.** -/
theorem same_answer (p : Ask.Cmd) (d : Data) : Answers (down p) asked (val d) ↔ Ask.Answers p Ask.asked d.toVal := by
  constructor
  · rintro ⟨n, h⟩
    rcases down_ends h (by simp) with ⟨m, v, v', g, r, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩
    · cases e; exact ⟨m, by rw [g, r.data.2 rfl]⟩
    · cases e
    · cases e
  · rintro ⟨n, h⟩
    obtain ⟨v', r, a⟩ := (co_forth n begun_is).1 _ h
    rw [r.data.1 rfl] at a; exact (down_begins p).answers.2 a
/-- It goes wrong exactly when the program does. -/
theorem down_wrong (p : Ask.Cmd) : Wrong (down p) asked ↔ Ask.Wrong p Ask.asked := by
  constructor
  · rintro ⟨n, h⟩
    have : ∀ {o}, go n (down p) asked = o → o = .wrong ∨ o = .silent → Ask.Wrong p Ask.asked := by
      intro o e k
      rcases down_ends e (by rcases k with rfl | rfl <;> simp) with ⟨_, _, _, _, _, e⟩ | ⟨m, g, _⟩ | ⟨m, g, _⟩
      · rcases k with rfl | rfl <;> cases e
      · exact ⟨m, .inl g⟩
      · exact ⟨m, .inr g⟩
    exact this rfl h
  · rintro ⟨n, h | h⟩
    · obtain ⟨m, a⟩ := (down_begins p).says ((co_forth n begun_is).2.1 h); exact ⟨m, .inl a⟩
    · obtain ⟨m, a⟩ := (down_begins p).quiet ((co_forth n begun_is).2.2 h); exact ⟨m, .inr a⟩
/-- And runs for ever exactly when it does. -/
theorem down_end (p : Ask.Cmd) : Ends (down p) asked ↔ Ask.Ends p Ask.asked := by
  constructor
  · rintro ⟨n, h⟩
    rcases down_ends rfl h with ⟨m, v, _, g, _, _⟩ | ⟨m, g, _⟩ | ⟨m, g, _⟩ <;> exact ⟨m, by simp [g]⟩
  · rintro ⟨n, h⟩
    have q := co_forth n (c := p) begun_is
    cases g : Ask.go n p Ask.asked with
    | next c ρ => exact absurd g (h _ _)
    | done v => obtain ⟨v', _, a⟩ := q.1 v g; obtain ⟨m, a⟩ := (down_begins p).answers.2 a; exact ⟨m, by simp [a]⟩
    | wrong => obtain ⟨m, a⟩ := (down_begins p).says (q.2.1 g); exact ⟨m, by simp [a]⟩
    | silent => obtain ⟨m, a⟩ := (down_begins p).quiet (q.2.2 g); exact ⟨m, by simp [a]⟩

/-- **The six forms**, sent, then without variables, then through the tower: the same answers. -/
theorem tower_down (p : Small.Prog) (d : Small.Data) (n : Nat) :
    Answers (tower n (down (Ask.down p))) asked (val (Ask.data' d)) ↔ Small.Ev .nil p d.toVal :=
  (tower_correct _ _ n).trans ((same_answer _ _).trans (Ask.same_answer p d))

#print axioms same_answer
#print axioms down_wrong
#print axioms down_end
#print axioms tower_down
end Kamea.Three
