import Kamea.Ask.Basic
import Kamea.Small.Basic

/-! # The six forms, by sending
Every program of the six forms (`Kamea/Small/Basic.lean`) becomes one that sends. A function
is a `split` closed up: it is sent its argument together with whatever waits for the answer,
and takes the two apart. The translation is Plotkin's (1975), with the pair of Curien and
Herbelin (2000).

* `same_answer`: the same answers, in data. `tower_down`: and read by the interpreter, at any
  height.

The order of the six forms' evaluation (function, then argument) is written out here, in the
translation of `app` and `cons`. -/
namespace Kamea.Ask
open Kamea.Small (Prog)

def dead : Cmd := .send .nil .nil
/-- Where the variables are once `m` more are in front, `f` having said where they were. -/
def up (m : Nat) (f : Nat → Nat) : Nat → Nat := fun n => f n + m
/-- Inside a function: its argument is variable 1, and three are in front of the others. -/
def one (f : Nat → Nat) : Nat → Nat | 0 => 1 | n+1 => f n + 3
def two (f : Nat → Nat) : Nat → Nat | 0 => 0 | 1 => 1 | n+2 => f n + 3
/-- `tr p f k`: work out `p`, whose variable `n` is `f n`, and send what comes to variable `k`. -/
def tr : Prog → (Nat → Nat) → Nat → Cmd
  | .var n, f, k => .send (.var k) (.var (f n))
  | .lam b, f, k => .send (.var k) (.close (.split (.var 0) dead (tr b (one f) 0) dead))
  | .app a b, f, k => .send (.close (tr a (up 1 f) 0)) (.close
      (.send (.close (tr b (up 2 f) 0)) (.close (.send (.var 1) (.cons (.var 0) (.var (k+2)))))))
  | .nil, _, k => .send (.var k) .nil
  | .cons a b, f, k => .send (.close (tr a (up 1 f) 0)) (.close
      (.send (.close (tr b (up 2 f) 0)) (.close (.send (.var (k+2)) (.cons (.var 1) (.var 0))))))
  | .split c n p, f, k => .send (.close (tr c (up 1 f) 0)) (.close
      (.split (.var 0) (tr n (up 1 f) (k+1)) (tr p (two f) (k+3)) dead))
/-- A whole program: no variables but the two places of whoever asked. -/
def down (p : Prog) : Cmd := tr p (· + 2) 0

mutual
/-- A value of the six forms, and what stands for it here. -/
inductive Is : Small.Val → Val → Prop
  | nil : Is .nil .nil
  | pair {x y x' y'} : Is x x' → Is y y' → Is (.pair x y) (.pair x' y')
  | fn {b ρ f τ} : IsE ρ f τ → Is (.fn b ρ) (.box (.split (.var 0) dead (tr b (one f) 0) dead) τ)
inductive IsE : Small.Env → (Nat → Nat) → Env → Prop
  | nil {f τ} : (∀ n, τ.get (f n) = none) → IsE .nil f τ
  | cons {v v' ρ f τ} : τ.get (f 0) = some v' → Is v v' → IsE ρ (fun n => f (n+1)) τ → IsE (.cons v ρ) f τ
end
def data' : Small.Data → Data | .nil => .nil | .pair x y => .pair (data' x) (data' y)
theorem Is.data : ∀ {d : Small.Data} {v v'}, Is v v' → (v = d.toVal ↔ v' = (data' d).toVal)
  | .nil, _, _, h => by cases h <;> simp [data', Data.toVal, Small.Data.toVal]
  | .pair x y, _, _, h => by
    cases h with
    | pair a b => simp [data', Data.toVal, Small.Data.toVal, Is.data (d := x) a, Is.data (d := y) b]
    | _ => simp [data', Data.toVal, Small.Data.toVal]
theorem IsE.up1 : ∀ {ρ f τ} (w : Val), IsE ρ f τ → IsE ρ (up 1 f) (.cons w τ)
  | .nil, _, _, _, .nil h => .nil h
  | .cons _ _, _, _, w, .cons a b c => .cons a b (IsE.up1 w c)
theorem IsE.up2 {ρ f τ} (w x : Val) (h : IsE ρ f τ) : IsE ρ (up 2 f) (.cons w (.cons x τ)) := (h.up1 x).up1 w
theorem IsE.up3 {ρ f τ} (w x y : Val) (h : IsE ρ f τ) : IsE ρ (up 3 f) (.cons w (.cons x (.cons y τ))) :=
  (h.up2 x y).up1 w
theorem IsE.get : ∀ {ρ f τ} (n : Nat), IsE ρ f τ →
    (∃ v v', ρ.get n = some v ∧ τ.get (f n) = some v' ∧ Is v v') ∨ (ρ.get n = none ∧ τ.get (f n) = none)
  | .nil, _, _, n, .nil h => .inr ⟨by cases n <;> rfl, h n⟩
  | .cons _ _, _, _, 0, .cons a b _ => .inl ⟨_, _, rfl, a, b⟩
  | .cons _ _, _, _, n+1, .cons _ _ c => IsE.get n c

/-- Sending `v` to `κ`. -/
abbrev give (κ v : Val) (n : Nat) : Out := go n (.send (.var 0) (.var 1)) (.cons κ (.cons v .nil))
theorem give_is {n κ v c ρ} (h : step c ρ = step (.send (.var 0) (.var 1)) (.cons κ (.cons v .nil))) {r}
    (k : go n c ρ = .done r) : give κ v n = .done r := by
  cases n with
  | zero => cases k
  | succ n => simp only [give, go] at k ⊢; rwa [← h]
theorem give_box {n c σ v r} : give (.box c σ) v n = .done r ↔ ∃ m, n = m+1 ∧ go m c (.cons v σ) = .done r := by
  cases n with
  | zero => simp [give, go]
  | succ n => simp [give, go, step, look, Env.get]

/-- What the program comes to is sent on. -/
theorem sent {ρ p v} (h : Small.Ev ρ p v) : ∀ {f τ k κ r}, IsE ρ f τ → τ.get k = some κ →
    ∃ v', Is v v' ∧ ((∃ n, give κ v' n = .done r) → Answers (tr p f k) τ r) := by
  -- one step on, and giving
  have on : ∀ {c ρ c' ρ' r}, step c ρ = .next c' ρ' → Answers c' ρ' r → Answers c ρ r := fun h ⟨n, k⟩ =>
    ⟨n+1, by simp only [go, h]; exact k⟩
  have gv : ∀ {c ρ κ v r}, step c ρ = step (.send (.var 0) (.var 1)) (.cons κ (.cons v .nil)) →
      (∃ n, give κ v n = .done r) → Answers c ρ r := by
    rintro c ρ κ v r h ⟨n, k⟩
    cases n with
    | zero => cases k
    | succ n => exact ⟨n+1, by simp only [give, go] at k ⊢; rwa [h]⟩
  have bx : ∀ {c σ v r}, Answers c (.cons v σ) r → ∃ n, give (.box c σ) v n = .done r := fun ⟨n, k⟩ =>
    ⟨n+1, give_box.2 ⟨n, rfl, k⟩⟩
  induction h with
  | @var ρ n v e =>
    intro f τ k κ r hρ hk
    rcases hρ.get n with ⟨w, v', a, b, c⟩ | ⟨a, _⟩
    · cases e.symm.trans a
      exact ⟨v', c, gv (by simp [tr, step, look, hk, b, Env.get])⟩
    · rw [e] at a; cases a
  | lam => intro f τ k κ r hρ hk; exact ⟨_, .fn hρ, gv (by simp [tr, step, look, hk, Env.get])⟩
  | nil => intro f τ k κ r hρ hk; exact ⟨_, .nil, gv (by simp [tr, step, look, hk, Env.get])⟩
  | app _ _ _ i1 i2 i3 =>
    intro f τ k κ r hρ hk
    obtain ⟨vf, hf, t1⟩ := i1 (r := r) (hρ.up1 (.box _ τ)) (k := 0) rfl
    obtain ⟨vx, hx, t2⟩ := i2 (r := r) (hρ.up2 (.box _ (.cons vf τ)) vf) (k := 0) rfl
    cases hf with | fn hσ =>
    obtain ⟨v', hv, t3⟩ := i3 (r := r) (f := one _) (.cons (v' := vx) rfl hx (hσ.up3 κ vx (.pair vx κ))) (k := 0) (κ := κ) rfl
    exact ⟨v', hv, fun q => on rfl (t1 (bx (on rfl (t2 (bx (on
      (by simp only [step, look, Env.get, hk]; rfl) (on rfl (t3 q)))))))) ⟩
  | cons _ _ i1 i2 =>
    intro f τ k κ r hρ hk
    obtain ⟨vf, hf, t1⟩ := i1 (r := r) (hρ.up1 (.box _ τ)) (k := 0) rfl
    obtain ⟨vx, hx, t2⟩ := i2 (r := r) (hρ.up2 (.box _ (.cons vf τ)) vf) (k := 0) rfl
    exact ⟨_, .pair hf hx, fun q => on rfl (t1 (bx (on rfl (t2 (bx (gv
      (by simp [step, look, Env.get, hk]) q))))))⟩
  | none _ _ i1 i2 =>
    intro f τ k κ r hρ hk
    obtain ⟨vc, hc, t1⟩ := i1 (r := r) (hρ.up1 (.box _ τ)) (k := 0) rfl
    cases hc
    obtain ⟨v', hv, t2⟩ := i2 (r := r) (hρ.up1 .nil) (k := k+1) hk
    exact ⟨v', hv, fun q => on rfl (t1 (bx (on rfl (t2 q))))⟩
  | some _ _ i1 i2 =>
    intro f τ k κ r hρ hk
    obtain ⟨vc, hc, t1⟩ := i1 (r := r) (hρ.up1 (.box _ τ)) (k := 0) rfl
    cases hc with | @pair _ _ x' y' hx hy =>
    obtain ⟨v', hv, t2⟩ := i2 (r := r) (f := two _) (.cons (v' := y') rfl hy (.cons (v' := x') rfl hx (hρ.up3 y' x' (.pair x' y')))) (k := k+3) hk
    exact ⟨v', hv, fun q => on rfl (t1 (bx (on rfl (t2 q))))⟩

theorem inv {n c ρ c' ρ' r} (h : step c ρ = .next c' ρ') (k : go n c ρ = .done r) :
    ∃ m, n = m+1 ∧ go m c' ρ' = .done r := by
  cases n with
  | zero => cases k
  | succ n => exact ⟨n, rfl, by simpa only [go, h] using k⟩
/-- If an answer comes, the program came to something first, and that was sent on. -/
theorem came : ∀ (N : Nat) (p : Prog) {ρ f τ k κ r}, go N (tr p f k) τ = .done r → IsE ρ f τ → τ.get k = some κ →
    ∃ v v' n, Small.Ev ρ p v ∧ Is v v' ∧ n ≤ N ∧ give κ v' n = .done r := by
  intro N
  induction N using Nat.strongRecOn with | ind N ih =>
  intro p ρ f τ k κ r h hρ hk
  cases p with
  | var i =>
    rcases hρ.get i with ⟨w, v', a, b, c⟩ | ⟨a, b⟩
    · exact ⟨w, v', N, .var a, c, Nat.le_refl _, give_is (by simp [tr, step, look, hk, b, Env.get]) h⟩
    · have : step (tr (.var i) f k) τ = .silent := by simp only [tr, step, look, b]; split <;> simp_all
      cases N with
      | zero => cases h
      | succ N => simp [go, this] at h
  | lam b => exact ⟨_, _, N, .lam, .fn hρ, Nat.le_refl _, give_is (by simp [tr, step, look, hk, Env.get]) h⟩
  | nil => exact ⟨_, _, N, .nil, .nil, Nat.le_refl _, give_is (by simp [tr, step, look, hk, Env.get]) h⟩
  | app a b =>
    obtain ⟨m1, e', h'⟩ := inv rfl h
    clear h; subst e'; rename' h' => h
    obtain ⟨vf, vf', n1, e1, r1, l1, h⟩ := ih m1 (by omega) a h (hρ.up1 _) rfl
    obtain ⟨m2, e', h'⟩ := give_box.1 h
    clear h; subst e'; rename' h' => h
    obtain ⟨m3, e', h'⟩ := inv rfl h
    clear h; subst e'; rename' h' => h
    obtain ⟨vx, vx', n2, e2, r2, l2, h⟩ := ih m3 (by omega) b h (hρ.up2 _ _) rfl
    obtain ⟨m4, e', h'⟩ := give_box.1 h
    clear h; subst e'; rename' h' => h
    cases r1 with
    | nil => cases m4 <;> simp [go, step, look, Env.get, hk] at h
    | pair => cases m4 <;> simp [go, step, look, Env.get, hk] at h
    | fn hσ =>
      obtain ⟨m5, e', h'⟩ := inv (by simp only [step, look, Env.get, hk]; rfl) h
      clear h; subst e'; rename' h' => h
      obtain ⟨m6, e', h'⟩ := inv rfl h
      clear h; subst e'; rename' h' => h
      obtain ⟨v, v', n, e3, r3, l3, h⟩ := ih m6 (by omega) _ h
        (.cons (v' := vx') rfl r2 (hσ.up3 κ vx' (.pair vx' κ))) (κ := κ) rfl
      exact ⟨v, v', n, .app e1 e2 e3, r3, by omega, h⟩
  | cons a b =>
    obtain ⟨m1, e', h'⟩ := inv rfl h
    clear h; subst e'; rename' h' => h
    obtain ⟨vf, vf', n1, e1, r1, l1, h⟩ := ih m1 (by omega) a h (hρ.up1 _) rfl
    obtain ⟨m2, e', h'⟩ := give_box.1 h
    clear h; subst e'; rename' h' => h
    obtain ⟨m3, e', h'⟩ := inv rfl h
    clear h; subst e'; rename' h' => h
    obtain ⟨vx, vx', n2, e2, r2, l2, h⟩ := ih m3 (by omega) b h (hρ.up2 _ _) rfl
    obtain ⟨m4, e', h'⟩ := give_box.1 h
    clear h; subst e'; rename' h' => h
    exact ⟨_, _, m4, .cons e1 e2, .pair r1 r2, by omega, give_is (by simp [step, look, Env.get, hk]) h⟩
  | split c n p =>
    obtain ⟨m1, e', h'⟩ := inv rfl h
    clear h; subst e'; rename' h' => h
    obtain ⟨vc, vc', n1, e1, r1, l1, h⟩ := ih m1 (by omega) c h (hρ.up1 _) rfl
    obtain ⟨m2, e', h'⟩ := give_box.1 h
    clear h; subst e'; rename' h' => h
    cases r1 with
    | nil =>
      obtain ⟨m3, e', h'⟩ := inv rfl h
      clear h; subst e'; rename' h' => h
      obtain ⟨v, v', n, e2, r2, l2, h⟩ := ih m3 (by omega) n h (hρ.up1 _) (k := k+1) hk
      exact ⟨v, v', n, .none e1 e2, r2, by omega, h⟩
    | @pair _ _ x' y' hx hy =>
      obtain ⟨m3, e', h'⟩ := inv rfl h
      clear h; subst e'; rename' h' => h
      obtain ⟨v, v', n, e2, r2, l2, h⟩ := ih m3 (by omega) p h
        (.cons (v' := y') rfl hy (.cons (v' := x') rfl hx (hρ.up3 y' x' (.pair x' y')))) (k := k+3) hk
      exact ⟨v, v', n, .some e1 e2, r2, by omega, h⟩
    | fn =>
      rcases m2 with _ | _ | _ <;> simp [go, step, look, Env.get, dead] at h

/-- **The same answers.** -/
theorem same_answer (p : Prog) (d : Small.Data) :
    Answers (down p) asked (data' d).toVal ↔ Small.Ev .nil p d.toVal := by
  have h0 : IsE .nil (· + 2) asked := .nil fun _ => rfl
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨v, v', m, e, i, _, g⟩ := came n p h h0 (k := 0) rfl
    cases m with
    | zero => cases g
    | succ m =>
      simp [give, go, step, look, Env.get] at g
      rwa [← i.data.2 g]
  · intro h
    obtain ⟨v', i, t⟩ := sent h (r := (data' d).toVal) h0 (k := 0) rfl
    exact t ⟨1, by rw [i.data.1 rfl]; rfl⟩
/-- And through the tower, at any height. -/
theorem tower_down (p : Prog) (d : Small.Data) (n : Nat) :
    Answers (tower n (down p)) asked (data' d).toVal ↔ Small.Ev .nil p d.toVal :=
  (tower_correct _ _ n).trans (same_answer p d)

#print axioms same_answer
#print axioms tower_down
end Kamea.Ask
