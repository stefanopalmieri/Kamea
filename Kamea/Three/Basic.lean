import Kamea.Ask.Basic

/-! # Three places
`Kamea/Ask/` without variables. Whatever runs has three places and no others: *kept*, *left*
and *right*. `split` puts the two parts of a pair left and right. `close e c` says what it
keeps, `e`; when something is sent to it, `c` runs with that kept and what was sent on the left.
Nothing reaches outward for a name, so there is no scope, and nothing can be unbound: the rules
are silent in one case only, when something is sent to data.

That what a function keeps can be handed to it as data is closure conversion; that variables can
be had as places in nested pairs is in the categorical abstract machine of Cousineau, Curien and
Mauny. The three places are our arrangement.

* `self_interprets`, `tower_correct`, `tower_wrong`, `tower_ends`: it interprets itself, to any
  height, whatever the program does.
* `never_silent`: the interpreter never comes to where the rules are silent. -/
set_option linter.unusedVariables false
namespace Kamea.Three
open Kamea.Ask (Data tag)

mutual
/-- What can be sent. -/
inductive Exp | kept | left | right | nil | cons (a b : Exp) | close (e : Exp) (c : Cmd)
/-- What can be done. In `split w n p c`, `n` is for nil, `p` for a pair, `c` for something closed. -/
inductive Cmd | send (f x : Exp) | split (w : Exp) (n p c : Cmd)
end
/-- `out` and `wrong` are whoever asked: what is sent to `out` is the answer. -/
inductive Val | nil | pair (x y : Val) | box (k : Val) (c : Cmd) | out | wrong
/-- The three places. -/
structure St where
  kept : Val
  left : Val
  right : Val
/-- What an expression is. It is only read off, and always something. -/
def look (s : St) : Exp → Val
  | .kept => s.kept | .left => s.left | .right => s.right | .nil => .nil
  | .cons a b => .pair (look s a) (look s b) | .close e c => .box (look s e) c

inductive Out | done (v : Val) | next (c : Cmd) (s : St) | wrong | silent
/-- **The language**, one step. -/
def step : Cmd → St → Out
  | .send f x, s => match look s f with
    | .box k c => .next c ⟨k, look s x, .nil⟩
    | .out => .done (look s x)
    | .wrong => .wrong
    | _ => .silent
  | .split w n p c, s => match look s w with
    | .nil => .next n s
    | .pair x y => .next p ⟨s.kept, x, y⟩
    | _ => .next c s
def go : Nat → Cmd → St → Out
  | 0, c, s => .next c s
  | n+1, c, s => match step c s with | .next c' s' => go n c' s' | o => o
def Answers (c : Cmd) (s : St) (v : Val) : Prop := ∃ n, go n c s = .done v
/-- It sends to `wrong`. -/
def Says (c : Cmd) (s : St) : Prop := ∃ n, go n c s = .wrong
/-- It goes wrong: it sends to `wrong`, or comes to where the rules are silent. -/
def Wrong (c : Cmd) (s : St) : Prop := ∃ n, go n c s = .wrong ∨ go n c s = .silent
/-- One step or more. -/
def To (c : Cmd) (s : St) (c' : Cmd) (s' : St) : Prop := ∃ n, go (n+1) c s = .next c' s'

theorem go_add : ∀ {n m : Nat} {c s c' s'}, go n c s = .next c' s' → go (n+m) c s = go m c' s'
  | 0, m, c, s, c', s', h => by cases h; rw [Nat.zero_add]
  | n+1, m, c, s, c', s', h => by
    rw [Nat.add_right_comm]; simp only [go] at h ⊢
    split at h <;> rename_i e
    · exact go_add h
    · exact absurd h (e _ _)
theorem go_stop : ∀ {n m : Nat} {c s o}, go n c s = o → (∀ c' s', o ≠ .next c' s') → go (n+m) c s = o
  | 0, m, c, s, o, h, k => absurd h.symm (k _ _)
  | n+1, m, c, s, o, h, k => by
    rw [Nat.add_right_comm]; simp only [go] at h ⊢
    split at h <;> rename_i e
    · exact go_stop h k
    · rw [← h]
/-- At most one way to end. -/
theorem one_end {n m : Nat} {c s o o'} (h : go n c s = o) (h' : go m c s = o')
    (k : ∀ c' s', o ≠ .next c' s') (k' : ∀ c' s', o' ≠ .next c' s') : o = o' := by
  rw [← go_stop (m := m) h k, Nat.add_comm, go_stop h' k']
theorem To.trans {c s c' s' c'' s''} (h : To c s c' s') (k : To c' s' c'' s'') : To c s c'' s'' := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, k⟩ := k
  exact ⟨n+1+m, by rw [Nat.add_assoc (n+1)]; exact (go_add h).trans k⟩
theorem To.answers {c s c' s' v} (h : To c s c' s') : Answers c s v ↔ Answers c' s' v := by
  obtain ⟨n, h⟩ := h
  constructor
  · rintro ⟨m, k⟩; exact ⟨m, by rw [← go_add h, Nat.add_comm]; exact go_stop k (by simp)⟩
  · rintro ⟨m, k⟩; exact ⟨_, (go_add h).trans k⟩
theorem To.says {c s c' s'} (h : To c s c' s') : Says c' s' → Says c s := by
  obtain ⟨n, h⟩ := h; rintro ⟨m, k⟩; exact ⟨_, (go_add h).trans k⟩

/-! ## Programs as data -/
def val : Data → Val | .nil => .nil | .pair x y => .pair (val x) (val y)
def mark (n : Nat) : Data := .pair (tag n) .nil
mutual
def repE : Exp → Data
  | .nil => .nil | .kept => mark 0 | .left => mark 1 | .right => mark 2
  | .close e c => .pair (tag 3) (.pair (repE e) (rep c))
  | .cons a b => .pair (tag 5) (.pair (repE a) (repE b))
def rep : Cmd → Data
  | .send f x => .pair (tag 4) (.pair (repE f) (repE x))
  | .split w n p c => .pair (tag 6) (.pair (repE w) (.pair (rep n) (.pair (rep p) (rep c))))
end
def text : Data → Exp | .nil => .nil | .pair x y => .cons (text x) (text y)
theorem text_is (s : St) : ∀ d : Data, look s (text d) = val d
  | .nil => rfl | .pair x y => by simp [text, look, text_is s x, text_is s y, val]

/-! ## The interpreter -/
/-- It is sent `(((self . wrong) . kept) . (left . right)) . (text . waiting)`: itself and where to
say `wrong`, the three places of the program, and the program. An expression's value goes to
`waiting`; a program needs none. -/
def body : Cmd :=
  .split .left (.send .nil .nil) (.send (.close .left (.split .left (.send .nil .nil) (.send (.close (.cons .kept .right) (.split .left (.split .kept (.send .nil .nil) (.send .right .nil) (.send .nil .nil)) (.send (.close (.cons .right .kept) (.split .left (.split .kept (.send .nil .nil) (.split .right (.send .nil .nil) (.send (.close .right (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.send .kept .right) (.send .nil .nil)) (.send .nil .nil))) .left) (.send .nil .nil)) (.send .nil .nil)) (.split .right (.split .kept (.send .nil .nil) (.split .right (.send .nil .nil) (.send (.close .right (.split .left (.send .nil .nil) (.split .right (.send .nil .nil) (.send .kept .left) (.send .nil .nil)) (.send .nil .nil))) .left) (.send .nil .nil)) (.send .nil .nil)) (.split .right (.split .kept (.send .nil .nil) (.split .right (.send .nil .nil) (.send (.close .right (.split .left (.send .nil .nil) (.split .right (.send .nil .nil) (.send .kept .right) (.send .nil .nil)) (.send .nil .nil))) .left) (.send .nil .nil)) (.send .nil .nil)) (.split .right (.split .kept (.send .nil .nil) (.send (.close .right (.split .left (.send .nil .nil) (.send (.close (.cons .left (.close (.cons .right .kept) (.send (.close .left (.split .left (.send .nil .nil) (.send (.close (.cons .left (.cons .kept .right)) (.split .left (.send .nil .nil) (.send .right (.close .kept (.send (.close (.cons .left .nil) (.split .left (.send .nil .nil) (.send (.close (.cons .left .kept) (.split .left (.send .nil .nil) (.send (.close (.cons .left .kept) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.send (.close .left (.split .left (.send .nil .nil) (.send (.close (.cons .kept .left) (.split .left (.send .nil .nil) (.send (.close (.cons (.cons .kept .right) (.cons .left .nil)) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.send .left .kept) (.send .nil .nil)) (.send .nil .nil))) .kept) (.send .nil .nil))) .right) (.send .nil .nil))) .kept) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil))) .right) (.send .nil .nil))) .right) (.send .nil .nil))) .kept))) (.send .nil .nil))) .right) (.send .nil .nil))) .kept))) (.split .left (.send .nil .nil) (.send (.close (.cons .left .kept) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.send .left .kept) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil))) .left) (.send .nil .nil))) .kept) (.send .nil .nil))) .left) (.send .nil .nil)) (.split .right (.split .kept (.send .nil .nil) (.send (.close .right (.split .left (.send .nil .nil) (.send (.close (.cons .left (.close (.cons .right .kept) (.send (.close .left (.split .left (.send .nil .nil) (.send (.close (.cons .left (.close (.cons .kept .right) (.send (.close (.cons .left .kept) (.split .left (.send .nil .nil) (.split .left (.split .kept (.send .nil .nil) (.split .right (.send .nil .nil) (.split .right (.send .nil .nil) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.send .right .nil) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil)) (.split .kept (.send .nil .nil) (.split .right (.send .nil .nil) (.split .right (.send .nil .nil) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.send .right .nil) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil)) (.send (.close .left (.split .left (.send .nil .nil) (.send .kept .left) (.send .nil .nil))) .kept)) (.send .nil .nil))) .kept))) (.split .left (.send .nil .nil) (.send (.close (.cons .left .kept) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.send .left .kept) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil))) .left) (.send .nil .nil))) .right) (.send .nil .nil))) .kept))) (.split .left (.send .nil .nil) (.send (.close (.cons .left .kept) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.send .left .kept) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil))) .left) (.send .nil .nil))) .kept) (.send .nil .nil))) .left) (.send .nil .nil)) (.split .right (.split .kept (.send .nil .nil) (.send (.close .right (.split .left (.send .nil .nil) (.send (.close (.cons .left (.close (.cons .right .kept) (.send (.close .left (.split .left (.send .nil .nil) (.send (.close (.cons .left (.close (.cons .kept .right) (.send (.close .left (.split .left (.send .nil .nil) (.send (.close (.cons .left .kept) (.split .left (.send .nil .nil) (.send .right .kept) (.send .nil .nil))) .right) (.send .nil .nil))) .kept))) (.split .left (.send .nil .nil) (.send (.close (.cons .left .kept) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.send .left .kept) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil))) .left) (.send .nil .nil))) .right) (.send .nil .nil))) .kept))) (.split .left (.send .nil .nil) (.send (.close (.cons .left .kept) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.send .left .kept) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil))) .left) (.send .nil .nil))) .kept) (.send .nil .nil))) .left) (.send .nil .nil)) (.split .kept (.send .nil .nil) (.send (.close .right (.split .left (.send .nil .nil) (.send (.close (.cons .left (.close (.cons .right .kept) (.split .left (.split .kept (.send .nil .nil) (.send (.close .right (.split .left (.send .nil .nil) (.send (.close (.cons .left .nil) (.split .left (.send .nil .nil) (.send (.close (.cons .left .kept) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.send .left .kept) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil))) .left) (.send .nil .nil))) .kept) (.send .nil .nil))) .left) (.send .nil .nil)) (.send (.close (.cons .left .right) (.split .left (.send .nil .nil) (.send (.close (.cons .kept .left) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.send (.close (.cons .kept .right) (.send (.close .left (.split .left (.send .nil .nil) (.send (.close (.cons .kept .right) (.split .left (.send .nil .nil) (.send (.close (.cons .kept .left) (.split .left (.send .nil .nil) (.split .right (.send .nil .nil) (.send (.close (.cons .kept (.cons .left .nil)) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.send .left .kept) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil))) .kept) (.send .nil .nil)) (.send .nil .nil))) .right) (.send .nil .nil))) .left) (.send .nil .nil))) .kept)) .left) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil))) .right) (.send .nil .nil))) .kept) (.split .kept (.send .nil .nil) (.send (.close .right (.split .left (.send .nil .nil) (.split .right (.send .nil .nil) (.send (.close (.cons .right .nil) (.split .left (.send .nil .nil) (.send (.close (.cons .left .kept) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.send .left .kept) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil))) .left) (.send .nil .nil))) .kept) (.send .nil .nil)) (.send .nil .nil))) .left) (.send .nil .nil))))) (.split .left (.send .nil .nil) (.send (.close (.cons .left .kept) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.send .left .kept) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil))) .left) (.send .nil .nil))) .kept) (.send .nil .nil))) .left) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil))) .left) (.send .nil .nil))) .left) (.send .nil .nil))) .right) (.send .nil .nil)
def self : Exp := .close .nil body
def interp (p : Cmd) : Cmd :=
  .send self (.cons (.cons (.cons (.cons self .right) .nil) (.cons .left .right)) (.cons (text (rep p)) .nil))

/-- A program by itself: whoever asked is on its left and right. -/
abbrev asked : St := ⟨.nil, .out, .wrong⟩
abbrev I : Val := .box .nil body
/-- The three places, as the interpreter holds them. -/
abbrev held (k a b : Val) : Val := .pair (.pair (.pair I .wrong) k) (.pair a b)
/-- The interpreter about to read `t`. -/
abbrev at' (t k a b w : Val) : St := ⟨.nil, .pair (held k a b) (.pair t w), .nil⟩
/-- What it answers for `close e c`. -/
def made : Cmd := .send (.close (.cons .left .nil) (.split .left (.send .nil .nil) (.send (.close (.cons .left .kept) (.split .left (.send .nil .nil) (.send (.close (.cons .left .kept) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.send (.close .left (.split .left (.send .nil .nil) (.send (.close (.cons .kept .left) (.split .left (.send .nil .nil) (.send (.close (.cons (.cons .kept .right) (.cons .left .nil)) (.split .left (.send .nil .nil) (.split .left (.send .nil .nil) (.send .left .kept) (.send .nil .nil)) (.send .nil .nil))) .kept) (.send .nil .nil))) .right) (.send .nil .nil))) .kept) (.send .nil .nil)) (.send .nil .nil)) (.send .nil .nil))) .right) (.send .nil .nil))) .right) (.send .nil .nil))) .kept

/-- Tries so many steps, one more each time. -/
macro "paces" : tactic => `(tactic| first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩ | exact ⟨10, rfl⟩ | exact ⟨11, rfl⟩ | exact ⟨12, rfl⟩ | exact ⟨13, rfl⟩ | exact ⟨14, rfl⟩ | exact ⟨15, rfl⟩ | exact ⟨16, rfl⟩ | exact ⟨17, rfl⟩ | exact ⟨18, rfl⟩ | exact ⟨19, rfl⟩ | exact ⟨20, rfl⟩ | exact ⟨21, rfl⟩ | exact ⟨22, rfl⟩ | exact ⟨23, rfl⟩ | exact ⟨24, rfl⟩ | exact ⟨25, rfl⟩ | exact ⟨26, rfl⟩ | exact ⟨27, rfl⟩ | exact ⟨28, rfl⟩ | exact ⟨29, rfl⟩ | exact ⟨30, rfl⟩ | exact ⟨31, rfl⟩ | exact ⟨32, rfl⟩ | exact ⟨33, rfl⟩ | exact ⟨34, rfl⟩ | exact ⟨35, rfl⟩ | exact ⟨36, rfl⟩ | exact ⟨37, rfl⟩ | exact ⟨38, rfl⟩ | exact ⟨39, rfl⟩ | exact ⟨40, rfl⟩ | exact ⟨41, rfl⟩ | exact ⟨42, rfl⟩ | exact ⟨43, rfl⟩ | exact ⟨44, rfl⟩)

/-- The value on the left, and what stands for it in the interpreter's run. -/
inductive VR : Val → Val → Prop
  | nil : VR .nil .nil
  | pair {x y x' y'} : VR x x' → VR y y' → VR (.pair x y) (.pair x' y')
  | out : VR .out .out
  | wrong : VR .wrong .wrong
  | box {k k' c x y z w} : VR k k' → VR (.box k c) (.box (.pair (val (rep c)) (.pair k' (.pair (held x y z) w))) made)
theorem VR.data : ∀ {d : Data} {v v' : Val}, VR v v' → (v = val d ↔ v' = val d)
  | .nil, _, _, h => by cases h <;> simp [val]
  | .pair x y, _, _, h => by
    cases h with
    | pair a b => simp [val, VR.data (d := x) a, VR.data (d := y) b]
    | _ => simp [val]

theorem reads : ∀ (w : Exp) {s : St} {k a b} (K κ), VR s.kept k → VR s.left a → VR s.right b →
    ∃ v', VR (look s w) v' ∧ To body (at' (val (repE w)) k a b (.box κ K)) K ⟨κ, v', .nil⟩
  | .nil, _, _, _, _, K, κ, _, _, _ => ⟨_, .nil, by paces⟩
  | .kept, _, _, _, _, K, κ, h, _, _ => ⟨_, h, by paces⟩
  | .left, _, _, _, _, K, κ, _, h, _ => ⟨_, h, by paces⟩
  | .right, _, _, _, _, K, κ, _, _, h => ⟨_, h, by paces⟩
  | .close e c, s, k, a, b, K, κ, hk, ha, hb => by
    obtain ⟨K1, κ1, t1, H⟩ : ∃ K1 κ1, To body (at' (val (repE (.close e c))) k a b (.box κ K)) body (at' (val (repE e)) k a b (.box κ1 K1)) ∧
        ∀ x, To K1 ⟨κ1, x, .nil⟩ K ⟨κ, .box (.pair (val (rep c)) (.pair x (.pair (held k a b) (.box κ K)))) made, .nil⟩ :=
      ⟨_, _, by paces, fun x => by paces⟩
    obtain ⟨x', rx, tx⟩ := reads e K1 κ1 hk ha hb
    exact ⟨_, .box rx, t1.trans (tx.trans (H x'))⟩
  | .cons x y, s, k, a, b, K, κ, hk, ha, hb => by
    obtain ⟨K1, κ1, t1, H⟩ : ∃ K1 κ1, To body (at' (val (repE (.cons x y))) k a b (.box κ K)) body (at' (val (repE x)) k a b (.box κ1 K1)) ∧
        ∀ v, ∃ K2 κ2, To K1 ⟨κ1, v, .nil⟩ body (at' (val (repE y)) k a b (.box κ2 K2)) ∧
          ∀ u, To K2 ⟨κ2, u, .nil⟩ K ⟨κ, .pair v u, .nil⟩ :=
      ⟨_, _, by paces, fun x => ⟨_, _, by paces, fun y => by paces⟩⟩
    obtain ⟨x', rx, tx⟩ := reads x K1 κ1 hk ha hb
    obtain ⟨K2, κ2, t2, H⟩ := H x'
    obtain ⟨y', ry, ty⟩ := reads y K2 κ2 hk ha hb
    exact ⟨_, .pair rx ry, t1.trans (tx.trans (t2.trans (ty.trans (H y'))))⟩

/-- What the interpreter holds is what the program has. -/
def Holds (s : St) (k a b : Val) : Prop := VR s.kept k ∧ VR s.left a ∧ VR s.right b
/-- One step of the program is some steps of the interpreter; where the rules are silent, it
sends to `wrong`. -/
theorem sim (c : Cmd) {s : St} {k a b : Val} (w : Val) (h : Holds s k a b) :
    match step c s with
    | .done v => ∃ v', VR v v' ∧ Answers body (at' (val (rep c)) k a b w) v'
    | .next c' s' => ∃ k' a' b' w', Holds s' k' a' b' ∧ To body (at' (val (rep c)) k a b w) body (at' (val (rep c')) k' a' b' w')
    | .wrong => Says body (at' (val (rep c)) k a b w)
    | .silent => Says body (at' (val (rep c)) k a b w) := by
  obtain ⟨hk, ha, hb⟩ := h
  cases c with
  | send f x =>
    obtain ⟨K1, κ1, t1, H⟩ : ∃ K1 κ1, To body (at' (val (rep (.send f x))) k a b w) body (at' (val (repE f)) k a b (.box κ1 K1)) ∧
        ∀ g, ∃ K2 κ2, To K1 ⟨κ1, g, .nil⟩ body (at' (val (repE x)) k a b (.box κ2 K2)) ∧
          (∀ u, g = .nil → Says K2 ⟨κ2, u, .nil⟩) ∧ (∀ u y z, g = .pair y z → Says K2 ⟨κ2, u, .nil⟩) ∧
          (∀ u, g = .wrong → Says K2 ⟨κ2, u, .nil⟩) ∧ (∀ u, g = .out → Answers K2 ⟨κ2, u, .nil⟩ u) ∧
          ∀ u j c, g = .box j c → To K2 ⟨κ2, u, .nil⟩ c ⟨j, u, .nil⟩ := by
      refine ⟨_, _, by paces, fun g => ⟨_, _, by paces, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rintro u rfl; paces
      · rintro u y z rfl; paces
      · rintro u rfl; paces
      · rintro u rfl; paces
      · rintro u j c rfl; paces
    obtain ⟨g', rg, tg⟩ := reads f K1 κ1 hk ha hb
    obtain ⟨K2, κ2, t2, H1, H2, H3, H4, H5⟩ := H g'
    obtain ⟨x', rx, tx⟩ := reads x K2 κ2 hk ha hb
    have t := t1.trans (tg.trans (t2.trans tx))
    simp only [step]
    generalize look s f = g at rg ⊢
    cases rg with
    | nil => exact t.says (H1 _ rfl)
    | pair => exact t.says (H2 _ _ _ rfl)
    | wrong => exact t.says (H3 _ rfl)
    | out => exact ⟨x', rx, t.answers.2 (H4 _ rfl)⟩
    | box hj => exact ⟨_, _, _, .nil, ⟨hj, rx, .nil⟩, t.trans ((H5 _ _ _ rfl).trans (by paces))⟩
  | split e n p c =>
    obtain ⟨K1, κ1, t1, H1, H2, H3, H4, H5⟩ : ∃ K1 κ1, To body (at' (val (rep (.split e n p c))) k a b w) body (at' (val (repE e)) k a b (.box κ1 K1)) ∧
        To K1 ⟨κ1, .nil, .nil⟩ body (at' (val (rep n)) k a b .nil) ∧
        (∀ x y, To K1 ⟨κ1, .pair x y, .nil⟩ body (at' (val (rep p)) k x y .nil)) ∧
        To K1 ⟨κ1, .out, .nil⟩ body (at' (val (rep c)) k a b .nil) ∧
        To K1 ⟨κ1, .wrong, .nil⟩ body (at' (val (rep c)) k a b .nil) ∧
        ∀ j d, To K1 ⟨κ1, .box j d, .nil⟩ body (at' (val (rep c)) k a b .nil) :=
      ⟨_, _, by paces, by paces, fun x y => by paces, by paces, by paces, fun j d => by paces⟩
    obtain ⟨g', rg, tg⟩ := reads e K1 κ1 hk ha hb
    have t := t1.trans tg
    simp only [step]
    generalize look s e = g at rg ⊢
    cases rg with
    | nil => exact ⟨_, _, _, .nil, ⟨hk, ha, hb⟩, t.trans H1⟩
    | pair x y => exact ⟨_, _, _, .nil, ⟨hk, x, y⟩, t.trans (H2 _ _)⟩
    | out => exact ⟨_, _, _, .nil, ⟨hk, ha, hb⟩, t.trans H3⟩
    | wrong => exact ⟨_, _, _, .nil, ⟨hk, ha, hb⟩, t.trans H4⟩
    | box => exact ⟨_, _, _, .nil, ⟨hk, ha, hb⟩, t.trans (H5 _ _)⟩

theorem forth : ∀ (n : Nat) {c s k a b w}, Holds s k a b →
    (∀ v, go n c s = .done v → ∃ v', VR v v' ∧ Answers body (at' (val (rep c)) k a b w) v') ∧
    (go n c s = .wrong ∨ go n c s = .silent → Says body (at' (val (rep c)) k a b w))
  | 0, _, _, _, _, _, _, _ => ⟨fun _ h => (by cases h), fun h => (by rcases h with h | h <;> cases h)⟩
  | n+1, c, s, k, a, b, w, h => by
    have q := sim c w h
    simp only [go]
    cases g : step c s with
    | done v => rw [g] at q; exact ⟨fun _ e => (by cases e; exact q), fun e => (by rcases e with e | e <;> cases e)⟩
    | wrong => rw [g] at q; exact ⟨fun _ e => (by cases e), fun _ => q⟩
    | silent => rw [g] at q; exact ⟨fun _ e => (by cases e), fun _ => q⟩
    | next c' s' =>
      rw [g] at q; obtain ⟨k', a', b', w', h', t⟩ := q
      have q := forth n (c := c') (w := w') h'
      exact ⟨fun v e => let ⟨v', r, d⟩ := q.1 v e; ⟨v', r, t.answers.2 d⟩, fun e => t.says (q.2 e)⟩
/-- If the interpreter comes to an end, so does the program. -/
theorem back : ∀ (n : Nat) {c s k a b w o}, Holds s k a b → go n body (at' (val (rep c)) k a b w) = o →
    (∀ c' s', o ≠ .next c' s') → ∃ m o', go m c s = o' ∧ ∀ c' s', o' ≠ .next c' s' := by
  intro n
  induction n using Nat.strongRecOn with | ind n ih =>
  intro c s k a b w o h g no
  have q := sim c w h
  cases gs : step c s with
  | done v => exact ⟨1, _, by simp only [go, gs]; rfl, by simp⟩
  | wrong => exact ⟨1, _, by simp only [go, gs]; rfl, by simp⟩
  | silent => exact ⟨1, _, by simp only [go, gs]; rfl, by simp⟩
  | next c' s' =>
    rw [gs] at q; obtain ⟨k', a', b', w', h', m, t⟩ := q
    have : m+1 ≤ n := by
      by_contra q
      have := go_stop (m := m+1-n) g no
      rw [Nat.add_sub_of_le (by omega), t] at this
      exact no _ _ this.symm
    have g' : go (n-(m+1)) body (at' (val (rep c')) k' a' b' w') = o := by
      rw [← go_add t, Nat.add_sub_of_le this, g]
    obtain ⟨l, o', x, y⟩ := ih _ (by omega) h' g' no
    exact ⟨l+1, o', by simp only [go, gs]; exact x, y⟩

theorem begins (p : Cmd) : To (interp p) asked body (at' (val (rep p)) .nil .out .wrong .nil) :=
  ⟨0, by simp [go, step, interp, self, look, text_is]⟩
theorem here : Holds asked .nil .out .wrong := ⟨.nil, .out, .wrong⟩

/-- However the interpreter ends, the program ends, and in the same way. -/
theorem ends_so {p : Cmd} {n : Nat} {o} (h : go n (interp p) asked = o) (no : ∀ c' s', o ≠ .next c' s') :
    (∃ m v v', go m p asked = .done v ∧ VR v v' ∧ o = .done v') ∨ (Wrong p asked ∧ o = .wrong) := by
  obtain ⟨i, t⟩ := begins p
  have h : go n body (at' (val (rep p)) .nil .out .wrong .nil) = o := by
    rw [← go_add t, Nat.add_comm]; exact go_stop h no
  obtain ⟨m, o', g, no'⟩ := back n here h no
  cases o' with
  | next => exact absurd rfl (no' _ _)
  | done v =>
    obtain ⟨v', r, l, q⟩ := (forth m (w := .nil) here).1 v g
    exact .inl ⟨m, v, v', g, r, one_end h q no (by simp)⟩
  | wrong => obtain ⟨l, q⟩ := (forth m (w := .nil) here).2 (.inl g); exact .inr ⟨⟨m, .inl g⟩, one_end h q no (by simp)⟩
  | silent => obtain ⟨l, q⟩ := (forth m (w := .nil) here).2 (.inr g); exact .inr ⟨⟨m, .inr g⟩, one_end h q no (by simp)⟩

/-- **It interprets itself.** Any program has the same answer, in data, when it is read. -/
theorem self_interprets (p : Cmd) (d : Data) :
    Answers (interp p) asked (val d) ↔ Answers p asked (val d) := by
  constructor
  · rintro ⟨n, h⟩
    rcases ends_so h (by simp) with ⟨m, v, v', g, r, e⟩ | ⟨_, e⟩
    · cases e; exact ⟨m, by rw [g, r.data.2 rfl]⟩
    · cases e
  · rintro ⟨n, h⟩
    obtain ⟨v', r, a⟩ := (forth n (w := .nil) here).1 _ h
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
def Ends (c : Cmd) (s : St) : Prop := ∃ n, ∀ c' s', go n c s ≠ .next c' s'
/-- It runs for ever exactly when the program does. -/
theorem same_end (p : Cmd) : Ends (interp p) asked ↔ Ends p asked := by
  constructor
  · rintro ⟨n, h⟩
    rcases ends_so rfl h with ⟨m, v, _, g, _, _⟩ | ⟨⟨m, g⟩, _⟩
    · exact ⟨m, by simp [g]⟩
    · exact ⟨m, by rcases g with g | g <;> simp [g]⟩
  · rintro ⟨n, h⟩
    cases g : go n p asked with
    | next c s => exact absurd g (h _ _)
    | wrong => obtain ⟨m, q⟩ := (says_wrong p).2 ⟨n, .inl g⟩; exact ⟨m, by simp [q]⟩
    | silent => obtain ⟨m, q⟩ := (says_wrong p).2 ⟨n, .inr g⟩; exact ⟨m, by simp [q]⟩
    | done v =>
      obtain ⟨v', r, a⟩ := (forth n (w := .nil) here).1 _ g
      obtain ⟨m, q⟩ := (begins p).answers.2 a; exact ⟨m, by simp [q]⟩

def tower : Nat → Cmd → Cmd | 0, p => p | n+1, p => interp (tower n p)
/-- **The tower**: any program, any height. -/
theorem tower_correct (p : Cmd) (d : Data) : ∀ n, Answers (tower n p) asked (val d) ↔ Answers p asked (val d)
  | 0 => .rfl | n+1 => (self_interprets _ d).trans (tower_correct p d n)
theorem tower_wrong (p : Cmd) : ∀ n, Wrong (tower n p) asked ↔ Wrong p asked
  | 0 => .rfl | n+1 => (same_wrong _).trans (tower_wrong p n)
theorem tower_ends (p : Cmd) : ∀ n, Ends (tower n p) asked ↔ Ends p asked
  | 0 => .rfl | n+1 => (same_end _).trans (tower_ends p n)

/-- How long the interpreter's text is, in pairs. -/
theorem self_size : (repE self).size = 3859 := by decide +kernel

#print axioms self_interprets
#print axioms tower_correct
#print axioms tower_wrong
#print axioms tower_ends
#print axioms never_silent
#print axioms says_wrong
end Kamea.Three
