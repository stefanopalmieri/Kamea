import Kamea.Basic

/-! # An interpreter that states its own rules
The interpreter of `Kamea/Basic.lean` is short because it hands the work down: a call is
a call of the machine below, an argument is worked out when that machine works arguments out.
So it goes along with whatever machine it runs on (`Kamea/Lazy.lean`).

The one here states what the six forms leave to be understood: an argument is worked out before
the call; what is called is seen to be a function first; and where a program goes wrong nothing
comes of it. It is written so that it needs none of this itself: whatever it hands over is
already worked out, and says what kind of thing it is.

* `interp_anyhow`: it is right about every program, on any machine that puts off what it likes,
  works out the parts of a program in any order, and does as it likes where a program goes wrong.
* `settles`: so if on such a machine every program comes to the same directly and read, the
  machine's language is the six forms. `settles_applies`: there is such a machine.
* `tower_correct`: it interprets itself, to any height.

Passing on what is to be done with an answer, so as not to depend on the machine below, is
Reynolds's (*Definitional interpreters*, 1972). -/
set_option linter.unusedVariables false
namespace Kamea.Small.Settled
open Kamea.Small

/-! ## Programs that hand over only what is worked out
Read as a machine, one step at a time. It has no answer (`silent`) for a program that needs more
than that, or goes wrong. -/
/-- What needs no working out. -/
def look (ρ : Env) : Prog → Option Val
  | .var n => ρ.get n | .nil => some .nil | .lam b => some (.fn b ρ)
  | .cons a b => match look ρ a, look ρ b with | some x, some y => some (.pair x y) | _, _ => none
  | _ => none
inductive Out | done (v : Val) | next (p : Prog) (ρ : Env) | silent
def step : Prog → Env → Out
  | .app f x, ρ => match look ρ f, look ρ x with | some (.fn b σ), some v => .next b (.cons v σ) | _, _ => .silent
  | .split c n p, ρ => match look ρ c with
    | some .nil => .next n ρ | some (.pair x y) => .next p (.cons y (.cons x ρ)) | _ => .silent
  | p, ρ => match look ρ p with | some v => .done v | none => .silent
def go : Nat → Prog → Env → Out
  | 0, p, ρ => .next p ρ
  | n+1, p, ρ => match step p ρ with | .next p' ρ' => go n p' ρ' | o => o
def Ended (o : Out) : Prop := ∀ p ρ, o ≠ .next p ρ
/-- One step or more. -/
def To (p : Prog) (ρ : Env) (p' : Prog) (ρ' : Env) : Prop := ∃ n, go (n+1) p ρ = .next p' ρ'
theorem go_add : ∀ {n m : Nat} {c ρ c' ρ'}, go n c ρ = .next c' ρ' → go (n+m) c ρ = go m c' ρ'
  | 0, m, c, ρ, c', ρ', h => by cases h; rw [Nat.zero_add]
  | n+1, m, c, ρ, c', ρ', h => by
    rw [Nat.add_right_comm]; simp only [go] at h ⊢
    split at h <;> rename_i e
    · exact go_add h
    · exact absurd h (e _ _)
theorem go_stop : ∀ {n m : Nat} {c ρ o}, go n c ρ = o → Ended o → go (n+m) c ρ = o
  | 0, m, c, ρ, o, h, k => absurd h.symm (k _ _)
  | n+1, m, c, ρ, o, h, k => by
    rw [Nat.add_right_comm]; simp only [go] at h ⊢
    split at h <;> rename_i e
    · exact go_stop h k
    · rw [← h]
theorem one_end {n m : Nat} {c ρ o o'} (h : go n c ρ = o) (h' : go m c ρ = o') (k : Ended o) (k' : Ended o') : o = o' := by
  rw [← go_stop (m := m) h k, Nat.add_comm, go_stop h' k']
theorem To.trans {c ρ c' ρ' c'' ρ''} (h : To c ρ c' ρ') (k : To c' ρ' c'' ρ'') : To c ρ c'' ρ'' := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, k⟩ := k
  exact ⟨n+1+m, by rw [Nat.add_assoc (n+1)]; exact (go_add h).trans k⟩
theorem To.ends {c ρ c' ρ' o n} (t : To c ρ c' ρ') (h : go n c ρ = o) (k : Ended o) : ∃ m, m < n ∧ go m c' ρ' = o := by
  obtain ⟨j, t⟩ := t
  have : j+1 ≤ n := by
    refine Decidable.byContradiction fun q => ?_
    have := go_stop (m := j+1-n) h k
    rw [Nat.add_sub_of_le (by omega), t] at this
    exact k _ _ this.symm
  exact ⟨n-(j+1), by omega, by rw [← go_add t, Nat.add_sub_of_le this, h]⟩
theorem ended_done {v} : Ended (.done v) := fun _ _ h => by cases h
theorem ended_silent : Ended .silent := fun _ _ h => by cases h
theorem look_go {ρ p v} (h : look ρ p = some v) : go 1 p ρ = .done v := by
  cases p with
  | app => cases h
  | split => cases h
  | _ => simp only [go, step, h]

/-! ## The stranger's machine -/
mutual
/-- Values, with some put off: `later p ρ` is `p`, not yet worked out. -/
inductive Lv | nil | pair (x y : Lv) | fn (b : Prog) (ρ : LEnv) | later (p : Prog) (ρ : LEnv)
inductive LEnv | nil | cons (v : Lv) (ρ : LEnv)
end
def LEnv.get : LEnv → Nat → Option Lv
  | .nil, _ => none | .cons v _, 0 => some v | .cons _ ρ, n+1 => ρ.get n
/-- A machine: where it may put off an argument, or a part of a pair; where it may work it out at
once; and what it does when a program goes wrong. -/
structure Mach where
  off : LEnv → Prog → Prop
  now : LEnv → Prog → Prop
  one : ∀ ρ p, off ρ p ∨ now ρ p
  wild : LEnv → Prog → Lv → Prop
/-- What is to be done: work out a program; put something for an argument; see what a value is. -/
inductive Job | ev (ρ : LEnv) (p : Prog) | put (ρ : LEnv) (p : Prog) | force (a : Lv)
/-- What comes of it. The six rules are shared; nothing is said of the order in which the parts
of a program are worked out. -/
inductive Does (M : Mach) : Job → Lv → Prop
  | var {ρ n a w} : ρ.get n = some a → Does M (.force a) w → Does M (.ev ρ (.var n)) w
  | lam {ρ b} : Does M (.ev ρ (.lam b)) (.fn b ρ)
  | nil {ρ} : Does M (.ev ρ .nil) .nil
  | app {ρ f x b σ a r} : Does M (.ev ρ f) (.fn b σ) → Does M (.put ρ x) a → Does M (.ev (.cons a σ) b) r → Does M (.ev ρ (.app f x)) r
  | cons {ρ a b x y} : Does M (.put ρ a) x → Does M (.put ρ b) y → Does M (.ev ρ (.cons a b)) (.pair x y)
  | none {ρ c n p r} : Does M (.ev ρ c) .nil → Does M (.ev ρ n) r → Does M (.ev ρ (.split c n p)) r
  | some {ρ c n p x y r} : Does M (.ev ρ c) (.pair x y) → Does M (.ev (.cons y (.cons x ρ)) p) r → Does M (.ev ρ (.split c n p)) r
  | off {ρ p} : M.off ρ p → Does M (.put ρ p) (.later p ρ)
  | now {ρ p v} : M.now ρ p → Does M (.ev ρ p) v → Does M (.put ρ p) v
  | fnil : Does M (.force .nil) .nil
  | fpair {x y} : Does M (.force (.pair x y)) (.pair x y)
  | ffn {b ρ} : Does M (.force (.fn b ρ)) (.fn b ρ)
  | flater {p ρ v} : Does M (.ev ρ p) v → Does M (.force (.later p ρ)) v
  | wvar {ρ n r} : ρ.get n = none → M.wild ρ (.var n) r → Does M (.ev ρ (.var n)) r
  | wnil {ρ f x r} : Does M (.ev ρ f) .nil → M.wild ρ (.app f x) r → Does M (.ev ρ (.app f x)) r
  | wpair {ρ f x y z r} : Does M (.ev ρ f) (.pair y z) → M.wild ρ (.app f x) r → Does M (.ev ρ (.app f x)) r
  | wfn {ρ c n p b σ r} : Does M (.ev ρ c) (.fn b σ) → M.wild ρ (.split c n p) r → Does M (.ev ρ (.split c n p)) r
/-- What data an answer is, looked at all the way down. -/
inductive Shows (M : Mach) : Lv → Data → Prop
  | nil {a} : Does M (.force a) .nil → Shows M a .nil
  | pair {a x y d e} : Does M (.force a) (.pair x y) → Shows M x d → Shows M y e → Shows M a (.pair d e)
def Gives (M : Mach) (p : Prog) (d : Data) : Prop := ∃ a, Does M (.ev .nil p) a ∧ Shows M a d
def Stops (M : Mach) (p : Prog) : Prop := ∃ a, Does M (.ev .nil p) a

mutual
inductive Means : Lv → Val → Prop
  | nil : Means .nil .nil
  | pair {x y x' y'} : Means x x' → Means y y' → Means (.pair x y) (.pair x' y')
  | fn {b ρ ρ'} : MeansE ρ ρ' → Means (.fn b ρ) (.fn b ρ')
  | later {p ρ ρ' v} : MeansE ρ ρ' → look ρ' p = some v → Means (.later p ρ) v
inductive MeansE : LEnv → Env → Prop
  | nil : MeansE .nil .nil
  | cons {a v ρ ρ'} : Means a v → MeansE ρ ρ' → MeansE (.cons a ρ) (.cons v ρ')
end
theorem MeansE.get : ∀ {ρ ρ'} (n : Nat), MeansE ρ ρ' →
    (∃ a v, ρ.get n = some a ∧ ρ'.get n = some v ∧ Means a v) ∨ (ρ.get n = none ∧ ρ'.get n = none)
  | _, _, n, .nil => .inr ⟨rfl, rfl⟩
  | _, _, 0, .cons a _ => .inl ⟨_, _, rfl, rfl, a⟩
  | _, _, n+1, .cons _ b => MeansE.get n b
theorem look_cons {ρ a b v} (h : look ρ (.cons a b) = some v) :
    ∃ x y, look ρ a = some x ∧ look ρ b = some y ∧ v = .pair x y := by
  simp only [look] at h
  split at h
  · next x y e e' => cases h; exact ⟨x, y, e, e', rfl⟩
  · cases h

/-- It never needs more than is worked out, and never goes wrong. -/
def Clear (p : Prog) (ρ : Env) : Prop := ∀ n, go n p ρ ≠ .silent
theorem Clear.now {p ρ} (h : Clear p ρ) : step p ρ ≠ .silent := fun e => h 1 (by simp [go, e])
theorem Clear.next {p ρ p' ρ'} (h : Clear p ρ) (s : step p ρ = .next p' ρ') : Clear p' ρ' := fun n k =>
  h (n+1) (by simp only [go, s]; exact k)
theorem clear_look {ρ p v} (h : look ρ p = some v) : Clear p ρ := fun n k => by
  cases one_end k (look_go h) ended_silent ended_done
theorem app_look {f x ρ} (h : step (.app f x) ρ ≠ .silent) :
    ∃ b σ v, look ρ f = some (.fn b σ) ∧ look ρ x = some v ∧ step (.app f x) ρ = .next b (.cons v σ) := by
  simp only [step] at h ⊢
  split at h
  · next b σ v e e' => exact ⟨b, σ, v, e, e', rfl⟩
  · exact absurd rfl h
theorem split_look {c n p ρ} (h : step (.split c n p) ρ ≠ .silent) :
    (look ρ c = some .nil ∧ step (.split c n p) ρ = .next n ρ) ∨
    ∃ x y, look ρ c = some (.pair x y) ∧ step (.split c n p) ρ = .next p (.cons y (.cons x ρ)) := by
  simp only [step] at h ⊢
  split at h
  · next e => exact .inl ⟨e, rfl⟩
  · next x y e => exact .inr ⟨x, y, e, rfl⟩
  · exact absurd rfl h

/-- What the machine comes to is right. -/
def Good : Job → Lv → Prop
  | .ev ρ p, w => ∀ ρ', MeansE ρ ρ' → Clear p ρ' → ∃ v n, go n p ρ' = .done v ∧ Means w v
  | .put ρ p, a => ∀ ρ' v, MeansE ρ ρ' → look ρ' p = some v → Means a v
  | .force a, w => ∀ v, Means a v → Means w v
theorem Good.look {ρ p w ρ' v} (h : Good (.ev ρ p) w) (m : MeansE ρ ρ') (e : look ρ' p = some v) : Means w v := by
  obtain ⟨v', n, a, b⟩ := h ρ' m (clear_look e)
  cases one_end a (look_go e) ended_done ended_done; exact b
theorem sound {M : Mach} {j w} (h : Does M j w) : Good j w := by
  have on : ∀ {p ρ p' ρ' w}, step p ρ = .next p' ρ' → (∃ v n, go n p' ρ' = .done v ∧ Means w v) → ∃ v n, go n p ρ = .done v ∧ Means w v :=
    fun s ⟨v, n, a, b⟩ => ⟨v, n+1, by simp only [go, s]; exact a, b⟩
  induction h with
  | @var ρ n a w e _ i =>
    intro ρ' m c
    rcases m.get n with ⟨a', v, h1, h2, h3⟩ | ⟨h1, _⟩
    · cases e.symm.trans h1; exact ⟨v, 1, look_go h2, i v h3⟩
    · rw [e] at h1; cases h1
  | lam => exact fun ρ' m c => ⟨_, 1, rfl, .fn m⟩
  | nil => exact fun ρ' m c => ⟨_, 1, rfl, .nil⟩
  | app _ _ _ i1 i2 i3 =>
    intro ρ' m c
    obtain ⟨b, σ, v, e1, e2, s⟩ := app_look c.now
    cases i1.look m e1 with | fn mσ => exact on s (i3 _ (.cons (i2 _ _ m e2) mσ) (c.next s))
  | @cons ρ a b x y _ _ i1 i2 =>
    intro ρ' m c
    cases e : Settled.look ρ' (.cons a b) with
    | none => exact absurd (by simp [step, e]) c.now
    | some v => obtain ⟨x', y', e1, e2, rfl⟩ := look_cons e; exact ⟨_, 1, look_go e, .pair (i1 _ _ m e1) (i2 _ _ m e2)⟩
  | none _ _ i1 i2 =>
    intro ρ' m c
    rcases split_look c.now with ⟨e, s⟩ | ⟨x, y, e, s⟩
    · exact on s (i2 _ m (c.next s))
    · cases i1.look m e
  | some _ _ i1 i2 =>
    intro ρ' m c
    rcases split_look c.now with ⟨e, s⟩ | ⟨x, y, e, s⟩
    · cases i1.look m e
    · cases i1.look m e with | pair a b => exact on s (i2 _ (.cons b (.cons a m)) (c.next s))
  | off _ => exact fun ρ' v m e => .later m e
  | now _ _ i => exact fun ρ' v m e => i.look m e
  | fnil => exact fun _ => id
  | fpair => exact fun _ => id
  | ffn => exact fun _ => id
  | flater _ i => intro v m; cases m with | later m e => exact i.look m e
  | @wvar ρ n r e _ =>
    intro ρ' m c
    rcases m.get n with ⟨a', v, h1, _⟩ | ⟨_, h2⟩
    · rw [e] at h1; cases h1
    · exact absurd (by simp [step, Settled.look, h2]) c.now
  | wnil _ _ i => intro ρ' m c; obtain ⟨_, _, _, e, _⟩ := app_look c.now; cases i.look m e
  | wpair _ _ i => intro ρ' m c; obtain ⟨_, _, _, e, _⟩ := app_look c.now; cases i.look m e
  | wfn _ _ i => intro ρ' m c; rcases split_look c.now with ⟨e, _⟩ | ⟨_, _, e, _⟩ <;> cases i.look m e

/-- It means `v`, and is not put off. -/
def Kind (w : Lv) (v : Val) : Prop := Means w v ∧ ∀ p ρ, w ≠ .later p ρ
/-- Every variable of `ρ` can be seen for what it is. -/
def Open (M : Mach) (ρ : LEnv) (ρ' : Env) : Prop :=
  ∀ n v, ρ'.get n = some v → ∃ a w, ρ.get n = some a ∧ Does M (.force a) w ∧ Kind w v
theorem can_ev {M ρ ρ'} (o : Open M ρ ρ') (m : MeansE ρ ρ') : ∀ p {v}, look ρ' p = some v → ∃ w, Does M (.ev ρ p) w ∧ Kind w v
  | .var n, v, h => by obtain ⟨a, w, e, f, k⟩ := o n v h; exact ⟨w, .var e f, k⟩
  | .nil, _, h => by cases h; exact ⟨_, .nil, .nil, by simp⟩
  | .lam b, _, h => by cases h; exact ⟨_, .lam, .fn m, by simp⟩
  | .cons a b, _, h => by
    obtain ⟨x, y, e1, e2, rfl⟩ := look_cons h
    have put : ∀ {p v}, look ρ' p = some v → (∃ w, Does M (.ev ρ p) w ∧ Kind w v) → ∃ w, Does M (.put ρ p) w ∧ Means w v := by
      rintro p v e ⟨w, d, k⟩
      rcases M.one ρ p with h | h
      · exact ⟨_, .off h, .later m e⟩
      · exact ⟨w, .now h d, k.1⟩
    obtain ⟨_, d1, k1⟩ := put e1 (can_ev o m a e1); obtain ⟨_, d2, k2⟩ := put e2 (can_ev o m b e2)
    exact ⟨_, .cons d1 d2, .pair k1 k2, by simp⟩
  | .app _ _, _, h => by cases h
  | .split _ _ _, _, h => by cases h
mutual
theorem can_force (M : Mach) : ∀ (a : Lv) (v : Val), Means a v → ∃ w, Does M (.force a) w ∧ Kind w v
  | .nil, _, h => ⟨_, .fnil, h, by simp⟩
  | .pair _ _, _, h => ⟨_, .fpair, h, by simp⟩
  | .fn _ _, _, h => ⟨_, .ffn, h, by simp⟩
  | .later p ρ, v, h => by
    cases h with | later m e => obtain ⟨w, d, k⟩ := can_ev (can_open M ρ _ m) m p e; exact ⟨w, .flater d, k⟩
theorem can_open (M : Mach) : ∀ (ρ : LEnv) (ρ' : Env), MeansE ρ ρ' → Open M ρ ρ'
  | .nil, _, h => by cases h; intro n v e; cases e
  | .cons a ρ, _, h => by
    cases h with | cons x y =>
    intro n v e
    cases n with
    | zero => cases e; obtain ⟨w, d, k⟩ := can_force M a _ x; exact ⟨a, w, rfl, d, k⟩
    | succ n => exact can_open M ρ _ y n v e
end
theorem can_put (M : Mach) {ρ ρ'} (m : MeansE ρ ρ') {p v} (e : look ρ' p = some v) : ∃ w, Does M (.put ρ p) w ∧ Means w v := by
  rcases M.one ρ p with h | h
  · exact ⟨_, .off h, .later m e⟩
  · obtain ⟨w, d, k⟩ := can_ev (can_open M _ _ m) m p e; exact ⟨w, .now h d, k.1⟩
/-- And whatever is right, the machine comes to. -/
theorem complete (M : Mach) : ∀ (n : Nat) {p ρ ρ' v}, MeansE ρ ρ' → go n p ρ' = .done v → ∃ w, Does M (.ev ρ p) w ∧ Means w v
  | 0, _, _, _, _, _, h => by cases h
  | n+1, p, ρ, ρ', v, m, h => by
    have triv : ∀ {p}, (∀ v, step p ρ' = .done v → look ρ' p = some v) → (∀ q σ, step p ρ' ≠ .next q σ) → go (n+1) p ρ' = .done v →
        ∃ w, Does M (.ev ρ p) w ∧ Means w v := by
      intro p a b h
      have e : look ρ' p = some v := by
        apply a
        simp only [go] at h
        exact h
      obtain ⟨w, d, k⟩ := can_ev (can_open M _ _ m) m p e; exact ⟨w, d, k.1⟩
    cases p with
    | var i => exact triv (fun v h => by simp only [step] at h; split at h <;> simp_all) (fun _ _ h => by simp only [step] at h; split at h <;> cases h) h
    | nil => exact triv (fun v h => by simpa [step, look] using h) (fun _ _ h => by simp [step, look] at h) h
    | lam b => exact triv (fun v h => by simpa [step, look] using h) (fun _ _ h => by simp [step, look] at h) h
    | cons a b => exact triv (fun v h => by simp only [step] at h; split at h <;> simp_all) (fun _ _ h => by simp only [step] at h; split at h <;> cases h) h
    | app f x =>
      have ns : step (.app f x) ρ' ≠ .silent := fun e => by simp [go, e] at h
      obtain ⟨b, σ, u, e1, e2, s⟩ := app_look ns
      simp only [go, s] at h
      obtain ⟨w1, d1, k1, z1⟩ := can_ev (can_open M _ _ m) m f e1
      obtain ⟨w2, d2, k2⟩ := can_put M m e2
      cases k1 with
      | later _ _ => exact absurd rfl (z1 _ _)
      | fn mσ => obtain ⟨w, d, k⟩ := complete M n (.cons k2 mσ) h; exact ⟨w, .app d1 d2 d, k⟩
    | split c a b =>
      have ns : step (.split c a b) ρ' ≠ .silent := fun e => by simp [go, e] at h
      rcases split_look ns with ⟨e, s⟩ | ⟨x, y, e, s⟩
      · simp only [go, s] at h
        obtain ⟨w1, d1, k1, z1⟩ := can_ev (can_open M _ _ m) m c e
        cases k1 with
        | later _ _ => exact absurd rfl (z1 _ _)
        | nil => obtain ⟨w, d, k⟩ := complete M n m h; exact ⟨w, .none d1 d, k⟩
      · simp only [go, s] at h
        obtain ⟨w1, d1, k1, z1⟩ := can_ev (can_open M _ _ m) m c e
        cases k1 with
        | later _ _ => exact absurd rfl (z1 _ _)
        | pair kx ky => obtain ⟨w, d, k⟩ := complete M n (.cons ky (.cons kx m)) h; exact ⟨w, .some d1 d, k⟩

/-- **A program that never needs more than is worked out, and never goes wrong, comes to the
same on every machine.** -/
theorem same_anyhow (M : Mach) {p : Prog} (c : Clear p .nil) :
    (∀ d : Data, Gives M p d ↔ ∃ n, go n p .nil = .done d.toVal) ∧ (Stops M p ↔ ∃ n v, go n p .nil = .done v) := by
  have shows : ∀ (d : Data) {a}, Means a d.toVal → Shows M a d := by
    intro d
    induction d with
    | nil => intro a m; obtain ⟨w, f, k, z⟩ := can_force M a _ m; cases k with | nil => exact .nil f | later => exact absurd rfl (z _ _)
    | pair x y i1 i2 =>
      intro a m; obtain ⟨w, f, k, z⟩ := can_force M a _ m
      cases k with | pair k1 k2 => exact .pair f (i1 k1) (i2 k2) | later => exact absurd rfl (z _ _)
  have shown : ∀ {a d}, Shows M a d → ∀ {v}, Means a v → v = d.toVal := by
    intro a d h
    induction h with
    | nil f => intro v m; cases sound f v m; rfl
    | pair f _ _ i1 i2 => intro v m; cases sound f v m with | pair a b => rw [i1 a, i2 b]; rfl
  refine ⟨fun d => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨a, e, h⟩; obtain ⟨v, n, g, m⟩ := sound e .nil .nil c; exact ⟨n, by rw [g, shown h m]⟩
  · rintro ⟨n, g⟩; obtain ⟨w, d', m⟩ := complete M n .nil g; exact ⟨w, d', shows d m⟩
  · rintro ⟨a, e⟩; obtain ⟨v, n, g, _⟩ := sound e .nil .nil c; exact ⟨n, v, g⟩
  · rintro ⟨n, v, g⟩; obtain ⟨w, d, _⟩ := complete M n .nil g; exact ⟨w, d⟩

/-! ## The interpreter
It is sent `(self . (text . (variables . waiting)))`. A value of the program carries its kind: nil
is nil, a pair is `((x . y) . nil)`, a function `(nil . (text . variables))`. -/
def turn : Prog := .lam (.app (.var 0) (.var 0))
/-- It never ends: what the interpreter does where a program goes wrong. -/
def loop : Prog := .app turn turn
def body : Prog :=
  .split (.var 0) .nil (.split (.var 0) .nil (.split (.var 0) .nil (.split (.var 3) (.app (.var 0) .nil) (.split (.var 1) (.split (.var 3) loop (.split (.var 2) (.app (.var 4) (.var 1)) (.app (.var 11) (.cons (.var 11) (.cons (.var 4) (.cons (.var 2) (.var 6))))))) (.split (.var 0) (.app (.var 4) (.cons .nil (.cons (.var 2) (.var 5)))) (.split (.var 0) (.split (.var 4) .nil (.app (.var 13) (.cons (.var 13) (.cons (.var 1) (.cons (.var 9) (.lam (.app (.var 14) (.cons (.var 14) (.cons (.var 1) (.cons (.var 10) (.lam (.split (.var 1) loop (.split (.var 1) (.split (.var 0) .nil (.app (.var 19) (.cons (.var 19) (.cons (.var 1) (.cons (.cons (.var 4) (.var 0)) (.var 14)))))) loop))))))))))))) (.split (.var 0) (.split (.var 6) .nil (.app (.var 15) (.cons (.var 15) (.cons (.var 1) (.cons (.var 11) (.lam (.app (.var 16) (.cons (.var 16) (.cons (.var 1) (.cons (.var 12) (.lam (.app (.var 12) (.cons (.cons (.var 1) (.var 0)) .nil))))))))))))) (.split (.var 8) .nil (.split (.var 0) .nil (.app (.var 19) (.cons (.var 19) (.cons (.var 3) (.cons (.var 15) (.lam (.split (.var 0) (.app (.var 20) (.cons (.var 20) (.cons (.var 2) (.cons (.var 16) (.var 15))))) (.split (.var 1) loop (.app (.var 24) (.cons (.var 24) (.cons (.var 5) (.cons (.cons (.var 0) (.cons (.var 1) (.var 20))) (.var 19)))))))))))))))))))))
/-- What is left when the kinds are taken off again. Of a function, only that it is one. -/
def bare : Prog :=
  .split (.var 0) .nil (.split (.var 0) .nil (.split (.var 1) (.app (.var 0) .nil) (.split (.var 1) (.app (.var 2) (.lam (.var 0))) (.app (.var 7) (.cons (.var 7) (.cons (.var 1) (.lam (.app (.var 8) (.cons (.var 8) (.cons (.var 1) (.lam (.app (.var 6) (.cons (.var 1) (.var 0))))))))))))))
def E : Prog := .lam (.app (.lam body) (.cons (.lam body) (.cons (.var 0) (.cons .nil
  (.lam (.app (.lam bare) (.cons (.lam bare) (.cons (.var 0) (.lam (.var 0))))))))))
/-- `p`, read by the interpreter. -/
def read (p : Prog) : Prog := .app E (text (rep p))

/-- The interpreter about to read `t`; `τ` is whatever it was made in. -/
abbrev at' (τ : Env) (t e k : Val) : Env := .cons (.pair (.fn body τ) (.pair t (.pair e k))) τ
abbrev bareAt (τ : Env) (v k : Val) : Env := .cons (.pair (.fn bare τ) (.pair v k)) τ
mutual
/-- A value of the program, and what stands for it in the interpreter's run. -/
inductive VR : Val → Val → Prop
  | nil : VR .nil .nil
  | pair {x y x' y'} : VR x x' → VR y y' → VR (.pair x y) (.pair (.pair x' y') .nil)
  | fn {b ρ e} : ER ρ e → VR (.fn b ρ) (.pair .nil (.pair (rep b).toVal e))
inductive ER : Env → Val → Prop
  | nil : ER .nil .nil
  | cons {v v' ρ e} : VR v v' → ER ρ e → ER (.cons v ρ) (.pair v' e)
end
/-- The same, but for what is in the functions. -/
inductive Like : Val → Val → Prop
  | nil : Like .nil .nil
  | pair {x y x' y'} : Like x x' → Like y y' → Like (.pair x y) (.pair x' y')
  | fn {b ρ b' ρ'} : Like (.fn b ρ) (.fn b' ρ')
theorem Like.data : ∀ {d : Data} {v v'}, Like v v' → (v = d.toVal ↔ v' = d.toVal)
  | .nil, _, _, h => by cases h <;> simp [Data.toVal]
  | .pair x y, _, _, h => by
    cases h with
    | pair a b => simp [Data.toVal, Like.data (d := x) a, Like.data (d := y) b]
    | _ => simp [Data.toVal]

macro "tread" : tactic => `(tactic| first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩ | exact ⟨10, rfl⟩ | exact ⟨11, rfl⟩ | exact ⟨12, rfl⟩ | exact ⟨13, rfl⟩ | exact ⟨14, rfl⟩ | exact ⟨15, rfl⟩ | exact ⟨16, rfl⟩ | exact ⟨17, rfl⟩ | exact ⟨18, rfl⟩ | exact ⟨19, rfl⟩ | exact ⟨20, rfl⟩ | exact ⟨21, rfl⟩ | exact ⟨22, rfl⟩ | exact ⟨23, rfl⟩ | exact ⟨24, rfl⟩ | exact ⟨25, rfl⟩)
/-- It is on its way to go on for ever. -/
def Lost (p : Prog) (ρ : Env) : Prop := ∃ σ, To p ρ loop σ
theorem loop_on : ∀ (n : Nat) (ρ : Env), ¬ Ended (go n loop ρ) := by
  have inner : ∀ (n : Nat) (σ ρ : Env), ¬ Ended (go n (.app (.var 0) (.var 0)) (.cons (.fn (.app (.var 0) (.var 0)) σ) ρ)) := by
    intro n
    induction n with
    | zero => intro σ ρ h; exact h _ _ rfl
    | succ n ih => intro σ ρ h; exact ih σ σ h
  intro n ρ h
  cases n with
  | zero => exact h _ _ rfl
  | succ n => exact inner n ρ ρ h
theorem Lost.never {p ρ} (h : Lost p ρ) {n o} (g : go n p ρ = o) (k : Ended o) : False := by
  obtain ⟨σ, t⟩ := h; obtain ⟨m, _, a⟩ := t.ends g k; exact loop_on m σ (by rw [a]; exact k)

theorem var_reads (τ : Env) (K : Prog) (κ : Env) : ∀ (n : Nat) {ρ e}, ER ρ e →
    match ρ.get n with
    | some v => ∃ v', VR v v' ∧ To body (at' τ (repVar n).toVal e (.fn K κ)) K (.cons v' κ)
    | none => Lost body (at' τ (repVar n).toVal e (.fn K κ))
  | 0, _, _, .nil => ⟨_, by tread⟩
  | _+1, _, _, .nil => ⟨_, by tread⟩
  | 0, _, _, .cons h _ => ⟨_, h, by tread⟩
  | n+1, _, _, .cons (v' := v') (ρ := ρ) (e := e) _ h => by
    have q := var_reads τ K κ n h
    have t : To body (at' τ (repVar (n+1)).toVal (.pair v' e) (.fn K κ)) body (at' τ (repVar n).toVal e (.fn K κ)) := by
      cases n <;> tread
    simp only [Env.get]
    cases g : ρ.get n with
    | some v => rw [g] at q; obtain ⟨v', a, b⟩ := q; exact ⟨v', a, t.trans b⟩
    | none => rw [g] at q; obtain ⟨σ, b⟩ := q; exact ⟨σ, t.trans b⟩
/-- What it does at a call: it works out what is called, then what it is called with, and looks
at the first before it goes in. -/
theorem at_app (τ : Env) (f x : Prog) (e k : Val) :
    ∃ K1 κ1, To body (at' τ (rep (.app f x)).toVal e k) body (at' τ (rep f).toVal e (.fn K1 κ1)) ∧
      ∀ g, ∃ K2 κ2, To K1 (.cons g κ1) body (at' τ (rep x).toVal e (.fn K2 κ2)) ∧
        ∀ v, (g = .nil → Lost K2 (.cons v κ2)) ∧ (∀ y z, g = .pair (.pair y z) .nil → Lost K2 (.cons v κ2)) ∧
          ∀ b s, g = .pair .nil (.pair b s) → To K2 (.cons v κ2) body (at' τ b (.pair v s) k) := by
  refine ⟨_, _, by tread, fun g => ⟨_, _, by tread, fun v => ⟨?_, ?_, ?_⟩⟩⟩
  · rintro rfl; exact ⟨_, by tread⟩
  · rintro y z rfl; exact ⟨_, by tread⟩
  · rintro b s rfl; tread
theorem at_cons (τ : Env) (a b : Prog) (e : Val) (K : Prog) (κ : Env) :
    ∃ K1 κ1, To body (at' τ (rep (.cons a b)).toVal e (.fn K κ)) body (at' τ (rep a).toVal e (.fn K1 κ1)) ∧
      ∀ x, ∃ K2 κ2, To K1 (.cons x κ1) body (at' τ (rep b).toVal e (.fn K2 κ2)) ∧
        ∀ y, To K2 (.cons y κ2) K (.cons (.pair (.pair x y) .nil) κ) :=
  ⟨_, _, by tread, fun x => ⟨_, _, by tread, fun y => by tread⟩⟩
theorem at_split (τ : Env) (c n p : Prog) (e k : Val) :
    ∃ K1 κ1, To body (at' τ (rep (.split c n p)).toVal e k) body (at' τ (rep c).toVal e (.fn K1 κ1)) ∧
      To K1 (.cons .nil κ1) body (at' τ (rep n).toVal e k) ∧
      (∀ x y, To K1 (.cons (.pair (.pair x y) .nil) κ1) body (at' τ (rep p).toVal (.pair y (.pair x e)) k)) ∧
      ∀ b, Lost K1 (.cons (.pair .nil b) κ1) :=
  ⟨_, _, by tread, by tread, fun x y => by tread, fun b => ⟨_, by tread⟩⟩

/-- What the program comes to is handed on. -/
theorem reads (τ : Env) {ρ p v} (h : Ev ρ p v) : ∀ {e} (K κ), ER ρ e →
    ∃ v', VR v v' ∧ To body (at' τ (rep p).toVal e (.fn K κ)) K (.cons v' κ) := by
  induction h with
  | @var ρ n v g => intro e K κ h; have q := var_reads τ K κ n h; rw [g] at q; exact q
  | lam => intro e K κ h; exact ⟨_, .fn h, by tread⟩
  | nil => intro e K κ h; exact ⟨_, .nil, by tread⟩
  | @app ρ f x b σ w r _ _ _ i1 i2 i3 =>
    intro e K κ h
    obtain ⟨K1, κ1, t1, H⟩ := at_app τ f x e (.fn K κ)
    obtain ⟨g, rg, tg⟩ := i1 K1 κ1 h
    cases rg with | fn hσ =>
    obtain ⟨K2, κ2, t2, H⟩ := H _
    obtain ⟨u, ru, tu⟩ := i2 K2 κ2 h
    obtain ⟨v', rv, tv⟩ := i3 K κ (.cons ru hσ)
    exact ⟨v', rv, t1.trans (tg.trans (t2.trans (tu.trans (((H u).2.2 _ _ rfl).trans tv))))⟩
  | @cons ρ a b x y _ _ i1 i2 =>
    intro e K κ h
    obtain ⟨K1, κ1, t1, H⟩ := at_cons τ a b e K κ
    obtain ⟨x', rx, tx⟩ := i1 K1 κ1 h
    obtain ⟨K2, κ2, t2, H⟩ := H x'
    obtain ⟨y', ry, ty⟩ := i2 K2 κ2 h
    exact ⟨_, .pair rx ry, t1.trans (tx.trans (t2.trans (ty.trans (H y'))))⟩
  | @none ρ c n p r _ _ i1 i2 =>
    intro e K κ h
    obtain ⟨K1, κ1, t1, H1, _, _⟩ := at_split τ c n p e (.fn K κ)
    obtain ⟨g, rg, tg⟩ := i1 K1 κ1 h
    cases rg
    obtain ⟨v', rv, tv⟩ := i2 K κ h
    exact ⟨v', rv, t1.trans (tg.trans (H1.trans tv))⟩
  | @some ρ c n p x y r _ _ i1 i2 =>
    intro e K κ h
    obtain ⟨K1, κ1, t1, _, H2, _⟩ := at_split τ c n p e (.fn K κ)
    obtain ⟨g, rg, tg⟩ := i1 K1 κ1 h
    cases rg with | pair rx ry =>
    obtain ⟨v', rv, tv⟩ := i2 K κ (.cons ry (.cons rx h))
    exact ⟨v', rv, t1.trans (tg.trans ((H2 _ _).trans tv))⟩
/-- If it comes to an end, however that is, the program came to something first, and that was
handed on. -/
theorem came (τ : Env) : ∀ (N : Nat) (p : Prog) {ρ e K κ o}, go N body (at' τ (rep p).toVal e (.fn K κ)) = o → Ended o → ER ρ e →
    ∃ v v' m, Ev ρ p v ∧ VR v v' ∧ m < N ∧ go m K (.cons v' κ) = o := by
  intro N
  induction N using Nat.strongRecOn with | ind N ih =>
  intro p ρ e K κ o g no h
  cases p with
  | var n =>
    have q := var_reads τ K κ n h
    cases e' : ρ.get n with
    | none => rw [e'] at q; exact (q.never g no).elim
    | some v => rw [e'] at q; obtain ⟨v', r, t⟩ := q; obtain ⟨m, l, a⟩ := t.ends g no; exact ⟨v, v', m, .var e', r, l, a⟩
  | lam b =>
    have t : To body (at' τ (rep (.lam b)).toVal e (.fn K κ)) K (.cons (.pair .nil (.pair (rep b).toVal e)) κ) := by tread
    obtain ⟨m, l, a⟩ := t.ends g no; exact ⟨_, _, m, .lam, .fn h, l, a⟩
  | nil =>
    have t : To body (at' τ (rep .nil).toVal e (.fn K κ)) K (.cons .nil κ) := by tread
    obtain ⟨m, l, a⟩ := t.ends g no; exact ⟨_, _, m, .nil, .nil, l, a⟩
  | app f x =>
    obtain ⟨K1, κ1, t1, H⟩ := at_app τ f x e (.fn K κ)
    obtain ⟨m1, l1, g⟩ := t1.ends g no
    obtain ⟨vf, vf', m2, e1, r1, l2, g⟩ := ih m1 l1 f g no h
    obtain ⟨K2, κ2, t2, H⟩ := H vf'
    obtain ⟨m3, l3, g⟩ := t2.ends g no
    obtain ⟨vx, vx', m4, e2, r2, l4, g4⟩ := ih m3 (by omega) x g no h
    cases r1 with
    | nil => exact (((H vx').1 rfl).never g4 no).elim
    | pair => exact (((H vx').2.1 _ _ rfl).never g4 no).elim
    | fn hσ =>
      obtain ⟨m5, l5, g5⟩ := ((H vx').2.2 _ _ rfl).ends g4 no
      obtain ⟨v, v', m6, e3, r3, l6, g6⟩ := ih m5 (by omega) _ g5 no (.cons r2 hσ)
      exact ⟨v, v', m6, .app e1 e2 e3, r3, by omega, g6⟩
  | cons a b =>
    obtain ⟨K1, κ1, t1, H⟩ := at_cons τ a b e K κ
    obtain ⟨m1, l1, g⟩ := t1.ends g no
    obtain ⟨vf, vf', m2, e1, r1, l2, g⟩ := ih m1 l1 a g no h
    obtain ⟨K2, κ2, t2, H⟩ := H vf'
    obtain ⟨m3, l3, g⟩ := t2.ends g no
    obtain ⟨vx, vx', m4, e2, r2, l4, g⟩ := ih m3 (by omega) b g no h
    obtain ⟨m5, l5, g⟩ := (H vx').ends g no
    exact ⟨_, _, m5, .cons e1 e2, .pair r1 r2, by omega, g⟩
  | split c n p =>
    obtain ⟨K1, κ1, t1, H1, H2, H3⟩ := at_split τ c n p e (.fn K κ)
    obtain ⟨m1, l1, g⟩ := t1.ends g no
    obtain ⟨vc, vc', m2, e1, r1, l2, g⟩ := ih m1 l1 c g no h
    cases r1 with
    | nil =>
      obtain ⟨m3, l3, g⟩ := H1.ends g no
      obtain ⟨v, v', m4, e2, r2, l4, g⟩ := ih m3 (by omega) n g no h
      exact ⟨v, v', m4, .none e1 e2, r2, by omega, g⟩
    | pair rx ry =>
      obtain ⟨m3, l3, g⟩ := (H2 _ _).ends g no
      obtain ⟨v, v', m4, e2, r2, l4, g⟩ := ih m3 (by omega) p g no (.cons ry (.cons rx h))
      exact ⟨v, v', m4, .some e1 e2, r2, by omega, g⟩
    | fn => exact ((H3 _).never g no).elim

theorem bares (τ : Env) : ∀ (v : Val) {v'} (K κ), VR v v' → ∃ r, Like v r ∧ To bare (bareAt τ v' (.fn K κ)) K (.cons r κ)
  | .nil, _, K, κ, h => by cases h; exact ⟨_, .nil, by tread⟩
  | .fn _ _, _, K, κ, h => by cases h; exact ⟨_, .fn, by tread⟩
  | .pair x y, _, K, κ, h => by
    cases h with | @pair _ _ x' y' a b =>
    obtain ⟨K1, κ1, t1, H⟩ : ∃ K1 κ1, To bare (bareAt τ (.pair (.pair x' y') .nil) (.fn K κ)) bare (bareAt τ x' (.fn K1 κ1)) ∧
        ∀ u, ∃ K2 κ2, To K1 (.cons u κ1) bare (bareAt τ y' (.fn K2 κ2)) ∧ ∀ w, To K2 (.cons w κ2) K (.cons (.pair u w) κ) :=
      ⟨_, _, by tread, fun u => ⟨_, _, by tread, fun w => by tread⟩⟩
    obtain ⟨u, l1, tu⟩ := bares τ x K1 κ1 a
    obtain ⟨K2, κ2, t2, H⟩ := H u
    obtain ⟨w, l2, tw⟩ := bares τ y K2 κ2 b
    exact ⟨_, .pair l1 l2, t1.trans (tu.trans (t2.trans (tw.trans (H w))))⟩

theorem look_text (ρ : Env) : ∀ d : Data, look ρ (text d) = some d.toVal
  | .nil => rfl | .pair x y => by simp [text, look, look_text ρ x, look_text ρ y, Data.toVal]
theorem begins (p : Prog) : ∃ τ K κ, To (read p) .nil body (at' τ (rep p).toVal .nil (.fn K κ)) ∧
    ∀ v v', VR v v' → ∃ r, Like v r ∧ ∃ n, go n K (.cons v' κ) = .done r := by
  have t : To (read p) .nil (.app (.lam body) (.cons (.lam body) (.cons (.var 0) (.cons .nil
      (.lam (.app (.lam bare) (.cons (.lam bare) (.cons (.var 0) (.lam (.var 0)))))))))) (.cons (rep p).toVal .nil) :=
    ⟨0, by simp [go, step, read, E, look, look_text]⟩
  refine ⟨.cons (rep p).toVal .nil, _, _, t.trans (by tread), fun v v' h => ?_⟩
  obtain ⟨r, l, m, u⟩ := bares (.cons v' (.cons (rep p).toVal .nil)) v (.var 0) (.cons v' (.cons (rep p).toVal .nil)) h
  refine ⟨r, l, 1+((m+1)+1), ?_⟩
  exact (go_add (n := 1) rfl).trans ((go_add u).trans rfl)
/-- Whatever program it reads, it comes to an end only with what the program came to. -/
theorem ends_so {p : Prog} {n o} (g : go n (read p) .nil = o) (no : Ended o) : ∃ v r, Ev .nil p v ∧ Like v r ∧ o = .done r := by
  obtain ⟨τ, K, κ, t, H⟩ := begins p
  obtain ⟨m, _, g⟩ := t.ends g no
  obtain ⟨v, v', j, e, r, _, g⟩ := came τ m p g no .nil
  obtain ⟨w, l, i, g'⟩ := H v v' r
  exact ⟨v, w, e, l, one_end g g' no ended_done⟩
theorem runs_so {p v} (h : Ev .nil p v) : ∃ r n, Like v r ∧ go n (read p) .nil = .done r := by
  obtain ⟨τ, K, κ, t, H⟩ := begins p
  obtain ⟨v', r, u⟩ := reads τ h K κ .nil
  obtain ⟨w, l, i, g⟩ := H v v' r
  obtain ⟨j, t⟩ := t.trans u
  exact ⟨w, _, l, (go_add t).trans g⟩
/-- **Whatever program it reads, the interpreter never needs more than is worked out, and never
goes wrong.** -/
theorem never_silent (p : Prog) : Clear (read p) .nil := fun n g => by
  obtain ⟨_, _, _, _, e⟩ := ends_so g ended_silent; cases e

/-- On this machine, `q` comes to what `p` comes to in the language. -/
structure Agrees (M : Mach) (q p : Prog) : Prop where
  answers : ∀ d : Data, Gives M q d ↔ Ev .nil p d.toVal
  ends : Stops M q ↔ ∃ v, Ev .nil p v
/-- **The interpreter is right about every program, on every machine.** -/
theorem interp_anyhow (M : Mach) (p : Prog) : Agrees M (read p) p where
  answers d := ((same_anyhow M (never_silent p)).1 d).trans <| by
    constructor
    · rintro ⟨n, g⟩; obtain ⟨v, r, e, l, q⟩ := ends_so g ended_done; cases q; rwa [l.data.2 rfl] at e
    · intro e; obtain ⟨r, n, l, g⟩ := runs_so e; exact ⟨n, by rw [g, l.data.1 rfl]⟩
  ends := (same_anyhow M (never_silent p)).2.trans <| by
    constructor
    · rintro ⟨n, r, g⟩; obtain ⟨v, _, e, _⟩ := ends_so g ended_done; exact ⟨v, e⟩
    · rintro ⟨v, e⟩; obtain ⟨r, n, _, g⟩ := runs_so e; exact ⟨n, r, g⟩
/-- **It settles the language.** If on some machine every program comes to the same directly and
read, then that machine's language is the six forms. -/
theorem settles (M : Mach) (answers : ∀ p d, Gives M p d ↔ Gives M (read p) d) (ends : ∀ p, Stops M p ↔ Stops M (read p))
    (p : Prog) : Agrees M p p :=
  ⟨fun d => (answers p d).trans ((interp_anyhow M p).answers d), (ends p).trans (interp_anyhow M p).ends⟩

/-! ## A machine that is right, and one that is not -/
/-- It puts nothing off, and nothing comes of a program that goes wrong. -/
def eager : Mach := ⟨fun _ _ => False, fun _ _ => True, fun _ _ => .inr trivial, fun _ _ _ => False⟩
theorem eager_is {j w} (h : Does eager j w) : match j with
    | .ev ρ p => ∀ ρ', MeansE ρ ρ' → ∃ v, Ev ρ' p v ∧ Means w v
    | .put ρ p => ∀ ρ', MeansE ρ ρ' → ∃ v, Ev ρ' p v ∧ Means w v
    | .force a => ∀ v, Means a v → Means w v := by
  have ev : ∀ (p : Prog) {ρ v}, look ρ p = some v → Ev ρ p v := by
    intro p
    induction p with
    | var => exact fun h => .var h
    | nil => intro ρ v h; cases h; exact .nil
    | lam => intro ρ v h; cases h; exact .lam
    | cons a b i1 i2 => intro ρ v h; obtain ⟨_, _, a, b, rfl⟩ := look_cons h; exact .cons (i1 a) (i2 b)
    | app => intro ρ v h; cases h
    | split => intro ρ v h; cases h
  induction h with
  | @var ρ n a w e _ i =>
    intro ρ' m
    rcases m.get n with ⟨a', v, h1, h2, h3⟩ | ⟨h1, _⟩
    · cases e.symm.trans h1; exact ⟨v, .var h2, i v h3⟩
    · rw [e] at h1; cases h1
  | lam => exact fun ρ' m => ⟨_, .lam, .fn m⟩
  | nil => exact fun ρ' m => ⟨_, .nil, .nil⟩
  | app _ _ _ i1 i2 i3 =>
    intro ρ' m
    obtain ⟨_, e1, k1⟩ := i1 _ m; obtain ⟨_, e2, k2⟩ := i2 _ m
    cases k1 with | fn mσ => obtain ⟨v, e3, k3⟩ := i3 _ (.cons k2 mσ); exact ⟨v, .app e1 e2 e3, k3⟩
  | cons _ _ i1 i2 =>
    intro ρ' m
    obtain ⟨_, e1, k1⟩ := i1 _ m; obtain ⟨_, e2, k2⟩ := i2 _ m; exact ⟨_, .cons e1 e2, .pair k1 k2⟩
  | none _ _ i1 i2 =>
    intro ρ' m
    obtain ⟨_, e1, k1⟩ := i1 _ m; cases k1; obtain ⟨v, e2, k2⟩ := i2 _ m; exact ⟨v, .none e1 e2, k2⟩
  | some _ _ i1 i2 =>
    intro ρ' m
    obtain ⟨_, e1, k1⟩ := i1 _ m
    cases k1 with | pair a b => obtain ⟨v, e2, k2⟩ := i2 _ (.cons b (.cons a m)); exact ⟨v, .some e1 e2, k2⟩
  | off h => exact h.elim
  | now _ _ i => exact i
  | fnil => exact fun _ => id
  | fpair => exact fun _ => id
  | ffn => exact fun _ => id
  | flater _ i => intro v m; cases m with | later m e => obtain ⟨u, e', k⟩ := i _ m; cases (ev _ e).one e'; exact k
  | wvar _ h => exact h.elim
  | wnil _ h => exact h.elim
  | wpair _ h => exact h.elim
  | wfn _ h => exact h.elim
theorem is_eager {ρ' p v} (h : Ev ρ' p v) : ∀ {ρ}, MeansE ρ ρ' → ∃ w, Does eager (.ev ρ p) w ∧ Kind w v := by
  induction h with
  | var e => intro ρ m; obtain ⟨a, w, h, f, k⟩ := can_open eager _ _ m _ _ e; exact ⟨w, .var h f, k⟩
  | lam => intro ρ m; exact ⟨_, .lam, .fn m, by simp⟩
  | nil => intro ρ m; exact ⟨_, .nil, .nil, by simp⟩
  | app _ _ _ i1 i2 i3 =>
    intro ρ m
    obtain ⟨_, d1, k1, z1⟩ := i1 m; obtain ⟨_, d2, k2, _⟩ := i2 m
    cases k1 with
    | later => exact absurd rfl (z1 _ _)
    | fn mσ => obtain ⟨w, d3, k3⟩ := i3 (.cons k2 mσ); exact ⟨w, .app d1 (.now trivial d2) d3, k3⟩
  | cons _ _ i1 i2 =>
    intro ρ m
    obtain ⟨_, d1, k1, _⟩ := i1 m; obtain ⟨_, d2, k2, _⟩ := i2 m
    exact ⟨_, .cons (.now trivial d1) (.now trivial d2), .pair k1 k2, by simp⟩
  | none _ _ i1 i2 =>
    intro ρ m
    obtain ⟨_, d1, k1, z1⟩ := i1 m
    cases k1 with
    | later => exact absurd rfl (z1 _ _)
    | nil => obtain ⟨w, d2, k2⟩ := i2 m; exact ⟨w, .none d1 d2, k2⟩
  | some _ _ i1 i2 =>
    intro ρ m
    obtain ⟨_, d1, k1, z1⟩ := i1 m
    cases k1 with
    | later => exact absurd rfl (z1 _ _)
    | pair a b => obtain ⟨w, d2, k2⟩ := i2 (.cons b (.cons a m)); exact ⟨w, .some d1 d2, k2⟩
theorem shown_is {M a d} (h : Shows M a d) : ∀ {v}, Means a v → v = d.toVal := by
  induction h with
  | nil f => intro v m; cases sound f v m; rfl
  | pair f _ _ i1 i2 => intro v m; cases sound f v m with | pair a b => rw [i1 a, i2 b]; rfl
theorem shows_is (M : Mach) : ∀ (d : Data) {a}, Means a d.toVal → Shows M a d
  | .nil, a, m => by
    obtain ⟨w, f, k, z⟩ := can_force M a _ m; cases k with | nil => exact .nil f | later => exact absurd rfl (z _ _)
  | .pair x y, a, m => by
    obtain ⟨w, f, k, z⟩ := can_force M a _ m
    cases k with | pair k1 k2 => exact .pair f (shows_is M x k1) (shows_is M y k2) | later => exact absurd rfl (z _ _)
/-- The eager machine's language is the six forms. -/
theorem eager_agrees (p : Prog) : Agrees eager p p where
  answers d := by
    constructor
    · rintro ⟨a, e, s⟩; obtain ⟨v, h, m⟩ := eager_is e _ .nil; rwa [shown_is s m] at h
    · intro h; obtain ⟨w, d', k⟩ := is_eager h .nil; exact ⟨w, d', shows_is _ d k.1⟩
  ends := by
    constructor
    · rintro ⟨a, e⟩; obtain ⟨v, h, _⟩ := eager_is e _ .nil; exact ⟨v, h⟩
    · rintro ⟨v, h⟩; obtain ⟨w, d, _⟩ := is_eager h .nil; exact ⟨w, d⟩
/-- So what `settles` asks for can be had. -/
theorem settles_applies : (∀ p d, Gives eager p d ↔ Gives eager (read p) d) ∧ ∀ p, Stops eager p ↔ Stops eager (read p) :=
  ⟨fun p d => ((eager_agrees p).answers d).trans ((interp_anyhow eager p).answers d).symm,
   fun p => (eager_agrees p).ends.trans (interp_anyhow eager p).ends.symm⟩

/-- **It interprets itself**, to any height. -/
theorem self_interprets (p : Prog) : (∀ d : Data, Ev .nil (read p) d.toVal ↔ Ev .nil p d.toVal) ∧
    ((∃ v, Ev .nil (read p) v) ↔ ∃ v, Ev .nil p v) :=
  ⟨fun d => ((eager_agrees _).answers d).symm.trans ((interp_anyhow eager p).answers d),
   (eager_agrees _).ends.symm.trans (interp_anyhow eager p).ends⟩
def tower : Nat → Prog → Prog | 0, p => p | n+1, p => read (tower n p)
theorem tower_correct (p : Prog) : ∀ n, (∀ d : Data, Ev .nil (tower n p) d.toVal ↔ Ev .nil p d.toVal) ∧
    ((∃ v, Ev .nil (tower n p) v) ↔ ∃ v, Ev .nil p v)
  | 0 => ⟨fun _ => .rfl, .rfl⟩
  | n+1 => ⟨fun d => ((self_interprets _).1 d).trans ((tower_correct p n).1 d), (self_interprets _).2.trans (tower_correct p n).2⟩

/-- It puts off all it may. -/
def lazy : Mach := ⟨fun _ _ => True, fun _ _ => False, fun _ _ => .inl trivial, fun _ _ _ => False⟩
/-- The lazy machine, run for so long. -/
def runs : Nat → Job → Option Lv
  | 0, _ => none
  | n+1, .ev ρ p => match p with
    | .var i => match ρ.get i with | some a => runs n (.force a) | none => none
    | .lam b => some (.fn b ρ) | .nil => some .nil
    | .cons a b => some (.pair (.later a ρ) (.later b ρ))
    | .app f x => match runs n (.ev ρ f) with | some (.fn b σ) => runs n (.ev (.cons (.later x ρ) σ) b) | _ => none
    | .split c a b => match runs n (.ev ρ c) with
      | some .nil => runs n (.ev ρ a) | some (.pair x y) => runs n (.ev (.cons y (.cons x ρ)) b) | _ => none
  | _+1, .put ρ p => some (.later p ρ)
  | n+1, .force a => match a with | .later p ρ => runs n (.ev ρ p) | a => some a
theorem runs_does : ∀ (n : Nat) {j w}, runs n j = some w → Does lazy j w
  | 0, _, _, h => by cases h
  | n+1, .put ρ p, w, h => by cases h; exact .off trivial
  | n+1, .force a, w, h => by
    cases a with
    | later p ρ => exact .flater (runs_does n h)
    | nil => cases h; exact .fnil
    | pair => cases h; exact .fpair
    | fn => cases h; exact .ffn
  | n+1, .ev ρ p, w, h => by
    cases p with
    | var i =>
      simp only [runs] at h; split at h
      · exact .var (by assumption) (runs_does n h)
      · cases h
    | lam => cases h; exact .lam
    | nil => cases h; exact .nil
    | cons => cases h; exact .cons (.off trivial) (.off trivial)
    | app f x =>
      simp only [runs] at h
      split at h
      · next b σ e => exact .app (runs_does n e) (.off trivial) (runs_does n h)
      · cases h
    | split c a b =>
      simp only [runs] at h
      split at h
      · next e => exact .none (runs_does n e) (runs_does n h)
      · next x y e => exact .some (runs_does n e) (runs_does n h)
      · cases h
/-- A function that does not look at its argument, called with one that never comes. -/
def careless : Prog := .app (.lam .nil) loop
theorem careless_never {v} : ¬ Ev .nil careless v := by
  have inner : ∀ {ρ p v}, Ev ρ p v → ∀ σ τ, p = .app (.var 0) (.var 0) → ρ = .cons (.fn (.app (.var 0) (.var 0)) σ) τ → False := by
    intro ρ p v h
    induction h with
    | app a b _ _ _ i => intro σ τ e r; cases e; subst r; cases a with | var a => cases b with | var b => cases a; cases b; exact i _ _ rfl rfl
    | _ => intro _ _ e; cases e
  intro h
  cases h with | app a b c => cases b with | app a b c => cases a; cases b; exact inner c _ _ rfl rfl
/-- **The short interpreter goes along with the machine.** On a lazy one this program gives nil,
directly and read by the short interpreter; in the six forms it gives nothing, and there too the
interpreter above says so. -/
theorem old_goes_along : Gives lazy careless .nil ∧ Gives lazy (Small.interp careless) .nil ∧
    ¬ Gives lazy (read careless) .nil ∧ ¬ ∃ v, Ev .nil careless v :=
  ⟨⟨.nil, runs_does 60 rfl, .nil .fnil⟩, ⟨.nil, runs_does 200 (by rfl), .nil .fnil⟩,
   fun h => careless_never (((interp_anyhow lazy careless).answers .nil).1 h), fun ⟨_, h⟩ => careless_never h⟩

def size : Data → Nat | .nil => 0 | .pair x y => size x + size y + 1
theorem E_size : size (rep E) = 2426 := by decide +kernel
theorem short_size : size (rep Small.self) = 629 := by decide +kernel

#print axioms never_silent
#print axioms interp_anyhow
#print axioms settles
#print axioms settles_applies
#print axioms tower_correct
#print axioms old_goes_along
#print axioms E_size
end Kamea.Small.Settled
