import Mathlib.Tactic.Common

/-! # Sending, and asking what kind
A language in which nothing returns. A program either looks at data, or *sends* something
finished to something closed, and that is all that is left to do: what is sent never has to
be worked out first. There is data (`nil`, `cons`) and there is what is known by use (`close`,
used by `send`). `split` asks which: empty, a pair, or closed. Of something closed a program
learns that and no more, as from Scheme's `procedure?`. So nothing it can be handed makes
`split` fail, and an interpreter can look before it sends. Whoever asks gives two places to
send to: `out` for an answer, and `wrong`.

This is continuation-passing style (Reynolds 1972, Plotkin 1975). That a function is a `split`
closed up, applied by sending it its argument together with whatever waits for the answer, is
in Curien and Herbelin, *The duality of computation* (2000).

The rules are silent in two cases only: something is sent to data, or a variable is bound by
nobody. There we say the program goes wrong.

* `self_interprets`, `tower_correct`: it interprets itself, to any height.
* `says_wrong`: where the program goes wrong, the interpreter says so, by sending to `wrong`.
* `never_silent`: whatever program it is given, the interpreter itself never comes to a case
  where the rules are silent. -/
set_option linter.unusedVariables false
namespace Kamea.Ask

mutual
/-- What can be sent. `var n` is the variable `n` binders out; `close c` binds one. -/
inductive Exp | var (n : Nat) | nil | cons (a b : Exp) | close (c : Cmd)
/-- What can be done. In `split w n p c`, `p` has the first part as variable 1, the second as 0; `c` is
for something closed. -/
inductive Cmd | send (f x : Exp) | split (w : Exp) (n p c : Cmd)
end
mutual
/-- `out` and `wrong` are whoever asked: what is sent to `out` is the answer. -/
inductive Val | nil | pair (x y : Val) | box (c : Cmd) (ρ : Env) | out | wrong
inductive Env | nil | cons (v : Val) (ρ : Env)
end
def Env.get : Env → Nat → Option Val
  | .nil, _ => none | .cons v _, 0 => some v | .cons _ ρ, n+1 => ρ.get n
/-- What an expression is. It is only read off: nothing runs. -/
def look (ρ : Env) : Exp → Option Val
  | .var n => ρ.get n
  | .nil => some .nil
  | .cons a b => match look ρ a, look ρ b with | some x, some y => some (.pair x y) | _, _ => none
  | .close c => some (.box c ρ)

inductive Out | done (v : Val) | next (c : Cmd) (ρ : Env) | wrong | silent
/-- **The language**, one step. -/
def step : Cmd → Env → Out
  | .send f x, ρ => match look ρ f, look ρ x with
    | some (.box c σ), some v => .next c (.cons v σ)
    | some .out, some v => .done v
    | some .wrong, some _ => .wrong
    | _, _ => .silent
  | .split w n p c, ρ => match look ρ w with
    | some .nil => .next n ρ
    | some (.pair x y) => .next p (.cons y (.cons x ρ))
    | some _ => .next c ρ
    | none => .silent
def go : Nat → Cmd → Env → Out
  | 0, c, ρ => .next c ρ
  | n+1, c, ρ => match step c ρ with | .next c' ρ' => go n c' ρ' | o => o
def Answers (c : Cmd) (ρ : Env) (v : Val) : Prop := ∃ n, go n c ρ = .done v
/-- It sends to `wrong`. -/
def Says (c : Cmd) (ρ : Env) : Prop := ∃ n, go n c ρ = .wrong
/-- It goes wrong: it sends to `wrong`, or comes to where the rules are silent. -/
def Wrong (c : Cmd) (ρ : Env) : Prop := ∃ n, go n c ρ = .wrong ∨ go n c ρ = .silent
/-- One step or more. -/
def To (c : Cmd) (ρ : Env) (c' : Cmd) (ρ' : Env) : Prop := ∃ n, go (n+1) c ρ = .next c' ρ'

theorem go_add : ∀ {n m : Nat} {c ρ c' ρ'}, go n c ρ = .next c' ρ' → go (n+m) c ρ = go m c' ρ'
  | 0, m, c, ρ, c', ρ', h => by cases h; rw [Nat.zero_add]
  | n+1, m, c, ρ, c', ρ', h => by
    rw [Nat.add_right_comm]; simp only [go] at h ⊢
    split at h <;> rename_i e
    · exact go_add h
    · exact absurd h (e _ _)
theorem go_stop : ∀ {n m : Nat} {c ρ o}, go n c ρ = o → (∀ c' ρ', o ≠ .next c' ρ') → go (n+m) c ρ = o
  | 0, m, c, ρ, o, h, k => absurd h.symm (k _ _)
  | n+1, m, c, ρ, o, h, k => by
    rw [Nat.add_right_comm]; simp only [go] at h ⊢
    split at h <;> rename_i e
    · exact go_stop h k
    · rw [← h]
/-- At most one way to end. -/
theorem one_end {n m : Nat} {c ρ o o'} (h : go n c ρ = o) (h' : go m c ρ = o')
    (k : ∀ c' ρ', o ≠ .next c' ρ') (k' : ∀ c' ρ', o' ≠ .next c' ρ') : o = o' := by
  rw [← go_stop (m := m) h k, Nat.add_comm, go_stop h' k']
theorem To.trans {c ρ c' ρ' c'' ρ''} (h : To c ρ c' ρ') (k : To c' ρ' c'' ρ'') : To c ρ c'' ρ'' := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, k⟩ := k
  exact ⟨n+1+m, by rw [Nat.add_assoc (n+1)]; exact (go_add h).trans k⟩
theorem To.answers {c ρ c' ρ' v} (h : To c ρ c' ρ') : Answers c ρ v ↔ Answers c' ρ' v := by
  obtain ⟨n, h⟩ := h
  constructor
  · rintro ⟨m, k⟩; exact ⟨m, by rw [← go_add h, Nat.add_comm]; exact go_stop k (by simp)⟩
  · rintro ⟨m, k⟩; exact ⟨_, (go_add h).trans k⟩
theorem To.says {c ρ c' ρ'} (h : To c ρ c' ρ') : Says c' ρ' → Says c ρ := by
  obtain ⟨n, h⟩ := h; rintro ⟨m, k⟩; exact ⟨_, (go_add h).trans k⟩

/-! ## Programs as data -/
inductive Data | nil | pair (x y : Data)
def Data.toVal : Data → Val | .nil => .nil | .pair x y => .pair x.toVal y.toVal
def tag : Nat → Data | 0 => .nil | n+1 => .pair .nil (tag n)
def repVar : Nat → Data | 0 => .pair .nil .nil | n+1 => .pair .nil (repVar n)
mutual
def repE : Exp → Data
  | .nil => .nil | .var n => repVar n | .close c => .pair (tag 1) (rep c)
  | .cons a b => .pair (tag 3) (.pair (repE a) (repE b))
def rep : Cmd → Data
  | .send f x => .pair (tag 2) (.pair (repE f) (repE x))
  | .split w n p c => .pair (tag 4) (.pair (repE w) (.pair (rep n) (.pair (rep p) (rep c))))
end
def text : Data → Exp | .nil => .nil | .pair x y => .cons (text x) (text y)
theorem text_is (ρ : Env) : ∀ d : Data, look ρ (text d) = some d.toVal
  | .nil => rfl | .pair x y => by simp [text, look, text_is ρ x, text_is ρ y, Data.toVal]

/-! ## The interpreter -/
/-- It is sent `(self . (text . (variables . waiting)))`. An expression's value goes to
`waiting`; a program needs none. -/
def body : Cmd :=
  .split (.var 0) (.send (.var 2) .nil) (.split (.var 0) (.send (.var 4) .nil) (.split (.var 0) (.send (.var 6) .nil) (.split (.var 3) (.send (.var 0) .nil) (.split (.var 1) (.split (.var 3) (.send (.var 10) .nil) (.split (.var 2) (.send (.var 4) (.var 1)) (.send (.var 11) (.cons (.var 11) (.cons (.var 4) (.cons (.var 2) (.var 6))))) (.send (.var 12) .nil)) (.send (.var 10) .nil)) (.split (.var 0) (.send (.var 4) (.close (.send (.var 10) (.cons (.var 10) (.cons (.var 3) (.cons (.cons (.var 0) (.var 6)) .nil)))))) (.split (.var 0) (.split (.var 4) (.send (.var 14) .nil) (.send (.var 13) (.cons (.var 13) (.cons (.var 1) (.cons (.var 9) (.close (.send (.var 14) (.cons (.var 14) (.cons (.var 1) (.cons (.var 10) (.close (.split (.var 1) (.send (.var 18) .nil) (.send (.var 20) .nil) (.send (.var 1) (.var 0))))))))))))) (.send (.var 14) .nil)) (.split (.var 0) (.split (.var 6) (.send (.var 16) .nil) (.send (.var 15) (.cons (.var 15) (.cons (.var 1) (.cons (.var 11) (.close (.send (.var 16) (.cons (.var 16) (.cons (.var 1) (.cons (.var 12) (.close (.send (.var 12) (.cons (.var 1) (.var 0))))))))))))) (.send (.var 16) .nil)) (.split (.var 8) (.send (.var 18) .nil) (.split (.var 0) (.send (.var 20) .nil) (.split (.var 0) (.send (.var 22) .nil) (.send (.var 21) (.cons (.var 21) (.cons (.var 5) (.cons (.var 17) (.close (.split (.var 0) (.send (.var 22) (.cons (.var 22) (.cons (.var 4) (.cons (.var 18) .nil)))) (.send (.var 24) (.cons (.var 24) (.cons (.var 4) (.cons (.cons (.var 0) (.cons (.var 1) (.var 20))) .nil)))) (.send (.var 22) (.cons (.var 22) (.cons (.var 1) (.cons (.var 18) .nil)))))))))) (.send (.var 22) .nil)) (.send (.var 20) .nil)) (.send (.var 18) .nil)) (.send (.var 16) .nil)) (.send (.var 14) .nil)) (.send (.var 12) .nil)) (.send (.var 10) .nil)) (.send (.var 8) .nil)) (.send (.var 6) .nil)) (.send (.var 4) .nil)) (.send (.var 2) .nil)
def self : Exp := .close body
def interp (p : Cmd) : Cmd :=
  .send self (.cons self (.cons (text (rep p)) (.cons (.cons (.var 0) (.cons (.var 1) .nil)) .nil)))

/-- A program by itself: whoever asked is its two variables. -/
abbrev asked : Env := .cons .out (.cons .wrong .nil)
abbrev I : Val := .box body asked
/-- The interpreter about to read `t`. -/
abbrev at' (t e k : Val) : Env := .cons (.pair I (.pair t (.pair e k))) asked
/-- What it answers for `close c`. -/
def made : Cmd := .send (.var 10) (.cons (.var 10) (.cons (.var 3) (.cons (.cons (.var 0) (.var 6)) .nil)))
def madeEnv (t e k : Val) : Env :=
  let T : Val := .pair (tag 1).toVal t
  .cons .nil (.cons .nil (.cons t (.cons (tag 1).toVal (.cons k (.cons e (.cons (.pair e k) (.cons T
    (.cons (.pair T (.pair e k)) (.cons I (.cons (.pair I (.pair T (.pair e k))) asked))))))))))

/-- Tries so many steps, one more each time. -/
macro "steps" : tactic => `(tactic| first
  | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩
  | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩ | exact ⟨10, rfl⟩ | exact ⟨11, rfl⟩
  | exact ⟨12, rfl⟩ | exact ⟨13, rfl⟩ | exact ⟨14, rfl⟩)
mutual
/-- The value on the left, and what stands for it in the interpreter's run. -/
inductive VR : Val → Val → Prop
  | nil : VR .nil .nil
  | pair {x y x' y'} : VR x x' → VR y y' → VR (.pair x y) (.pair x' y')
  | out : VR .out .out
  | wrong : VR .wrong .wrong
  | box {c ρ e k} : ER ρ e → VR (.box c ρ) (.box made (madeEnv (rep c).toVal e k))
inductive ER : Env → Val → Prop
  | nil : ER .nil .nil
  | cons {v v' ρ e} : VR v v' → ER ρ e → ER (.cons v ρ) (.pair v' e)
end
theorem VR.data : ∀ {d : Data} {v v' : Val}, VR v v' → (v = d.toVal ↔ v' = d.toVal)
  | .nil, _, _, h => by cases h <;> simp [Data.toVal]
  | .pair x y, _, _, h => by
    cases h with
    | pair a b => simp [Data.toVal, VR.data (d := x) a, VR.data (d := y) b]
    | _ => simp [Data.toVal]

theorem var_reads : ∀ (n : Nat) {ρ e} (K κ), ER ρ e →
    match ρ.get n with
    | some v => ∃ v', VR v v' ∧ To body (at' (repVar n).toVal e (.box K κ)) K (.cons v' κ)
    | none => Says body (at' (repVar n).toVal e (.box K κ))
  | 0, _, _, K, κ, .nil => (by steps)
  | _+1, _, _, K, κ, .nil => (by steps)
  | 0, _, _, K, κ, .cons h _ => ⟨_, h, by steps⟩
  | n+1, _, _, K, κ, .cons (ρ := ρ) (e := e) _ h => by
    have q := var_reads n K κ h
    simp only [Env.get]
    have t : ∀ v', To body (at' (repVar (n+1)).toVal (.pair v' e) (.box K κ)) body (at' (repVar n).toVal e (.box K κ)) := by
      intro v'; cases n <;> steps
    cases g : ρ.get n with
    | some v => rw [g] at q; obtain ⟨v', a, b⟩ := q; exact ⟨v', a, (t _).trans b⟩
    | none => rw [g] at q; exact (t _).says q

theorem reads : ∀ (w : Exp) {ρ e} (K κ), ER ρ e →
    match look ρ w with
    | some v => ∃ v', VR v v' ∧ To body (at' (repE w).toVal e (.box K κ)) K (.cons v' κ)
    | none => Says body (at' (repE w).toVal e (.box K κ))
  | .var n, _, _, K, κ, h => var_reads n K κ h
  | .nil, _, _, K, κ, h => ⟨_, .nil, by steps⟩
  | .close c, _, _, K, κ, h => ⟨_, .box h, by steps⟩
  | .cons a b, ρ, e, K, κ, h => by
    obtain ⟨K1, κ1, t1, H⟩ : ∃ K1 κ1, To body (at' (repE (.cons a b)).toVal e (.box K κ)) body (at' (repE a).toVal e (.box K1 κ1)) ∧
        ∀ x, ∃ K2 κ2, To K1 (.cons x κ1) body (at' (repE b).toVal e (.box K2 κ2)) ∧
          ∀ y, To K2 (.cons y κ2) K (.cons (.pair x y) κ) :=
      ⟨_, _, (by steps), fun x => ⟨_, _, (by steps), fun y => (by steps)⟩⟩
    have qa := reads a K1 κ1 h
    simp only [look]
    cases ga : look ρ a with
    | none => rw [ga] at qa; exact t1.says qa
    | some x =>
      rw [ga] at qa; obtain ⟨x', rx, tx⟩ := qa
      obtain ⟨K2, κ2, t2, H⟩ := H x'
      have qb := reads b K2 κ2 h
      cases gb : look ρ b with
      | none => rw [gb] at qb; exact (t1.trans (tx.trans t2)).says qb
      | some y =>
        rw [gb] at qb; obtain ⟨y', ry, ty⟩ := qb
        exact ⟨_, .pair rx ry, t1.trans (tx.trans (t2.trans (ty.trans (H y'))))⟩

/-- One step of the program is some steps of the interpreter; where the rules are silent, it
sends to `wrong`. -/
theorem sim (c : Cmd) {ρ : Env} {e : Val} (k : Val) (h : ER ρ e) :
    match step c ρ with
    | .done v => ∃ v', VR v v' ∧ Answers body (at' (rep c).toVal e k) v'
    | .next c' ρ' => ∃ e' k', ER ρ' e' ∧ To body (at' (rep c).toVal e k) body (at' (rep c').toVal e' k')
    | .wrong => Says body (at' (rep c).toVal e k)
    | .silent => Says body (at' (rep c).toVal e k) := by
  cases c with
  | send f x =>
    obtain ⟨K1, κ1, t1, H⟩ : ∃ K1 κ1, To body (at' (rep (.send f x)).toVal e k) body (at' (repE f).toVal e (.box K1 κ1)) ∧
        ∀ a, ∃ K2 κ2, To K1 (.cons a κ1) body (at' (repE x).toVal e (.box K2 κ2)) ∧
          (∀ b, a = .nil → Says K2 (.cons b κ2)) ∧ (∀ b y z, a = .pair y z → Says K2 (.cons b κ2)) ∧
          (∀ b, a = .wrong → Says K2 (.cons b κ2)) ∧ (∀ b, a = .out → Answers K2 (.cons b κ2) b) ∧
          ∀ b c σ, a = .box c σ → To K2 (.cons b κ2) c (.cons b σ) := by
      refine ⟨_, _, by steps, fun a => ⟨_, _, by steps, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rintro b rfl; steps
      · rintro b y z rfl; steps
      · rintro b rfl; steps
      · rintro b rfl; steps
      · rintro b c σ rfl; steps
    have qf := reads f K1 κ1 h
    simp only [step]
    cases gf : look ρ f with
    | none => rw [gf] at qf; exact t1.says qf
    | some a =>
      rw [gf] at qf; obtain ⟨a', ra, ta⟩ := qf
      obtain ⟨K2, κ2, t2, H1, H2, H3, H4, H5⟩ := H a'
      have qx := reads x K2 κ2 h
      have t := t1.trans (ta.trans t2)
      cases gx : look ρ x with
      | none => rw [gx] at qx; cases a <;> exact t.says qx
      | some b =>
        rw [gx] at qx; obtain ⟨b', rb, tb⟩ := qx
        have t := t.trans tb
        cases ra with
        | nil => exact t.says (H1 _ rfl)
        | pair => exact t.says (H2 _ _ _ rfl)
        | wrong => exact t.says (H3 _ rfl)
        | out => exact ⟨b', rb, t.answers.2 (H4 _ rfl)⟩
        | box hσ => exact ⟨_, .nil, .cons rb hσ, t.trans ((H5 _ _ _ rfl).trans (by steps))⟩
  | split w n p c =>
    obtain ⟨K1, κ1, t1, H1, H2, H3, H4, H5⟩ : ∃ K1 κ1, To body (at' (rep (.split w n p c)).toVal e k) body (at' (repE w).toVal e (.box K1 κ1)) ∧
        To K1 (.cons .nil κ1) body (at' (rep n).toVal e .nil) ∧
        (∀ x y, To K1 (.cons (.pair x y) κ1) body (at' (rep p).toVal (.pair y (.pair x e)) .nil)) ∧
        To K1 (.cons .out κ1) body (at' (rep c).toVal e .nil) ∧
        To K1 (.cons .wrong κ1) body (at' (rep c).toVal e .nil) ∧
        ∀ b σ, To K1 (.cons (.box b σ) κ1) body (at' (rep c).toVal e .nil) :=
      ⟨_, _, by steps, by steps, fun x y => by steps, by steps, by steps, fun b σ => by steps⟩
    have q := reads w K1 κ1 h
    simp only [step]
    cases g : look ρ w with
    | none => rw [g] at q; exact t1.says q
    | some a =>
      rw [g] at q; obtain ⟨a', ra, ta⟩ := q
      have t := t1.trans ta
      cases ra with
      | nil => exact ⟨e, .nil, h, t.trans H1⟩
      | pair a b => exact ⟨_, .nil, .cons b (.cons a h), t.trans (H2 _ _)⟩
      | out => exact ⟨e, .nil, h, t.trans H3⟩
      | wrong => exact ⟨e, .nil, h, t.trans H4⟩
      | box => exact ⟨e, .nil, h, t.trans (H5 _ _)⟩

theorem forth : ∀ (n : Nat) {c ρ e k}, ER ρ e →
    (∀ v, go n c ρ = .done v → ∃ v', VR v v' ∧ Answers body (at' (rep c).toVal e k) v') ∧
    (go n c ρ = .wrong ∨ go n c ρ = .silent → Says body (at' (rep c).toVal e k))
  | 0, _, _, _, _, _ => ⟨fun _ h => (by cases h), fun h => (by rcases h with h | h <;> cases h)⟩
  | n+1, c, ρ, e, k, h => by
    have s := sim c k h
    simp only [go]
    cases g : step c ρ with
    | done v => rw [g] at s; exact ⟨fun _ q => (by cases q; exact s), fun q => (by rcases q with q | q <;> cases q)⟩
    | wrong => rw [g] at s; exact ⟨fun _ q => (by cases q), fun _ => s⟩
    | silent => rw [g] at s; exact ⟨fun _ q => (by cases q), fun _ => s⟩
    | next c' ρ' =>
      rw [g] at s; obtain ⟨e', k', h', t⟩ := s
      have q := forth n (c := c') (k := k') h'
      exact ⟨fun v a => let ⟨v', r, b⟩ := q.1 v a; ⟨v', r, t.answers.2 b⟩, fun a => t.says (q.2 a)⟩
/-- If the interpreter comes to an end, so does the program. -/
theorem back : ∀ (n : Nat) {c ρ e k o}, ER ρ e → go n body (at' (rep c).toVal e k) = o →
    (∀ c' ρ', o ≠ .next c' ρ') → ∃ m o', go m c ρ = o' ∧ ∀ c' ρ', o' ≠ .next c' ρ' := by
  intro n
  induction n using Nat.strongRecOn with | ind n ih =>
  intro c ρ e k o h g no
  have s := sim c k h
  cases gs : step c ρ with
  | done v => exact ⟨1, _, by simp only [go, gs]; rfl, by simp⟩
  | wrong => exact ⟨1, _, by simp only [go, gs]; rfl, by simp⟩
  | silent => exact ⟨1, _, by simp only [go, gs]; rfl, by simp⟩
  | next c' ρ' =>
    rw [gs] at s; obtain ⟨e', k', h', m, t⟩ := s
    have : m+1 ≤ n := by
      by_contra q
      have := go_stop (m := m+1-n) g no
      rw [Nat.add_sub_of_le (by omega), t] at this
      exact no _ _ this.symm
    have g' : go (n-(m+1)) body (at' (rep c').toVal e' k') = o := by
      rw [← go_add t, Nat.add_sub_of_le this, g]
    obtain ⟨l, o', a, b⟩ := ih _ (by omega) h' g' no
    exact ⟨l+1, o', by simp only [go, gs]; exact a, b⟩

theorem begins (p : Cmd) : To (interp p) asked body (at' (rep p).toVal (.pair .out (.pair .wrong .nil)) .nil) :=
  ⟨0, by simp [go, step, interp, self, look, text_is, Env.get]⟩
theorem here : ER asked (.pair .out (.pair .wrong .nil)) := .cons .out (.cons .wrong .nil)

/-- However the interpreter ends, the program ends, and in the same way. -/
theorem ends_so {p : Cmd} {n : Nat} {o} (h : go n (interp p) asked = o) (no : ∀ c' ρ', o ≠ .next c' ρ') :
    (∃ m v v', go m p asked = .done v ∧ VR v v' ∧ o = .done v') ∨ (Wrong p asked ∧ o = .wrong) := by
  obtain ⟨i, t⟩ := begins p
  have h : go n body (at' (rep p).toVal (.pair .out (.pair .wrong .nil)) .nil) = o := by
    rw [← go_add t, Nat.add_comm]; exact go_stop h no
  obtain ⟨m, o', g, no'⟩ := back n here h no
  cases o' with
  | next => exact absurd rfl (no' _ _)
  | done v =>
    obtain ⟨v', r, l, q⟩ := (forth m (k := .nil) here).1 v g
    exact .inl ⟨m, v, v', g, r, one_end h q no (by simp)⟩
  | wrong => obtain ⟨l, q⟩ := (forth m (k := .nil) here).2 (.inl g); exact .inr ⟨⟨m, .inl g⟩, one_end h q no (by simp)⟩
  | silent => obtain ⟨l, q⟩ := (forth m (k := .nil) here).2 (.inr g); exact .inr ⟨⟨m, .inr g⟩, one_end h q no (by simp)⟩

/-- **It interprets itself.** Any program has the same answer, in data, when it is read. -/
theorem self_interprets (p : Cmd) (d : Data) :
    Answers (interp p) asked d.toVal ↔ Answers p asked d.toVal := by
  constructor
  · rintro ⟨n, h⟩
    rcases ends_so h (by simp) with ⟨m, v, v', g, r, e⟩ | ⟨_, e⟩
    · cases e; exact ⟨m, by rw [g, r.data.2 rfl]⟩
    · cases e
  · rintro ⟨n, h⟩
    obtain ⟨v', r, a⟩ := (forth n (k := .nil) here).1 _ h
    rw [r.data.1 rfl] at a; exact (begins p).answers.2 a
/-- **Whatever program it is given, the interpreter never comes to where the rules are silent.** -/
theorem never_silent (p : Cmd) (n : Nat) : go n (interp p) asked ≠ .silent := fun h => by
  rcases ends_so h (by simp) with ⟨_, _, _, _, _, e⟩ | ⟨_, e⟩ <;> cases e
/-- **It says `wrong` exactly when the program goes wrong.** -/
theorem says_wrong (p : Cmd) : Says (interp p) asked ↔ Wrong p asked := by
  constructor
  · rintro ⟨n, h⟩
    rcases ends_so h (by simp) with ⟨_, _, _, _, _, e⟩ | ⟨w, _⟩
    · cases e
    · exact w
  · rintro ⟨n, h⟩; exact (begins p).says ((forth n here).2 h)
theorem same_wrong (p : Cmd) : Wrong (interp p) asked ↔ Wrong p asked :=
  ⟨fun ⟨n, h⟩ => (says_wrong p).1 ⟨n, h.resolve_right (never_silent p n)⟩,
   fun h => let ⟨n, a⟩ := (says_wrong p).2 h; ⟨n, .inl a⟩⟩
def Ends (c : Cmd) (ρ : Env) : Prop := ∃ n, ∀ c' ρ', go n c ρ ≠ .next c' ρ'
/-- It runs for ever exactly when the program does. -/
theorem same_end (p : Cmd) : Ends (interp p) asked ↔ Ends p asked := by
  constructor
  · rintro ⟨n, h⟩
    rcases ends_so rfl h with ⟨m, v, _, g, _, _⟩ | ⟨⟨m, g⟩, _⟩
    · exact ⟨m, by simp [g]⟩
    · exact ⟨m, by rcases g with g | g <;> simp [g]⟩
  · rintro ⟨n, h⟩
    cases g : go n p asked with
    | next c ρ => exact absurd g (h _ _)
    | wrong => obtain ⟨m, q⟩ := (says_wrong p).2 ⟨n, .inl g⟩; exact ⟨m, by simp [q]⟩
    | silent => obtain ⟨m, q⟩ := (says_wrong p).2 ⟨n, .inr g⟩; exact ⟨m, by simp [q]⟩
    | done v =>
      obtain ⟨v', r, a⟩ := (forth n (k := .nil) here).1 _ g
      obtain ⟨m, q⟩ := (begins p).answers.2 a; exact ⟨m, by simp [q]⟩

def tower : Nat → Cmd → Cmd | 0, p => p | n+1, p => interp (tower n p)
/-- **The tower**: any program, any height. -/
theorem tower_correct (p : Cmd) (d : Data) : ∀ n, Answers (tower n p) asked d.toVal ↔ Answers p asked d.toVal
  | 0 => .rfl | n+1 => (self_interprets _ d).trans (tower_correct p d n)
theorem tower_wrong (p : Cmd) : ∀ n, Wrong (tower n p) asked ↔ Wrong p asked
  | 0 => .rfl | n+1 => (same_wrong _).trans (tower_wrong p n)
theorem tower_ends (p : Cmd) : ∀ n, Ends (tower n p) asked ↔ Ends p asked
  | 0 => .rfl | n+1 => (same_end _).trans (tower_ends p n)

def Data.size : Data → Nat | .nil => 0 | .pair x y => x.size + y.size + 1
/-- How long the interpreter's text is, in pairs. -/
theorem self_size : (repE self).size = 1456 := by decide +kernel

#print axioms self_interprets
#print axioms tower_correct
#print axioms tower_wrong
#print axioms never_silent
#print axioms says_wrong
#print axioms tower_ends
#print axioms self_size
end Kamea.Ask
