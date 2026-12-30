import Kamea.Small.Basic

/-! # The six forms: what they are needed for, and equals for equals
See `Kamea/Small/Basic.lean`. The arguments are those of `Kamea/Lisp/Needed.lean` and `Kamea/Lisp/Equals.lean`. -/
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
namespace Kamea.Small

inductive Kind | var | lam | app | nil | cons | split deriving DecidableEq
def uses (k : Kind) : Prog → Bool
  | .var _ => k = .var | .lam b => k = .lam || uses k b | .app f x => k = .app || uses k f || uses k x
  | .nil => k = .nil | .cons a b => k = .cons || uses k a || uses k b
  | .split c n p => k = .split || uses k c || uses k n || uses k p

/-! ## Looking -/
/-- What two values may differ in and look the same without the form `X`. -/
structure Look where
  X : Kind
  hole : Val → Val → Prop
  held : Prop
mutual
inductive Alike (S : Look) : Val → Val → Prop
  | hole {v v'} : S.hole v v' → Alike S v v'
  | nil : Alike S .nil .nil
  | pair {x y x' y'} : Alike S x x' → Alike S y y' → Alike S (.pair x y) (.pair x' y')
  | fn {b ρ ρ'} : uses S.X b = false → (S.held → AlikeE S ρ ρ') → Alike S (.fn b ρ) (.fn b ρ')
inductive AlikeE (S : Look) : Env → Env → Prop
  | nil : AlikeE S .nil .nil
  | cons {v v' ρ ρ'} : Alike S v v' → AlikeE S ρ ρ' → AlikeE S (.cons v ρ) (.cons v' ρ')
end
structure Look.Good (S : Look) : Prop where
  var : S.X ≠ .var → S.held
  split : S.X ≠ .split → ∀ v v', ¬ S.hole v v'
  data : ∀ v v', S.hole v v' → ∀ b σ, v ≠ .fn b σ
theorem AlikeE.get {S : Look} : ∀ {ρ ρ' : Env}, AlikeE S ρ ρ' → ∀ {i v v'}, ρ.get i = some v → ρ'.get i = some v' →
    Alike S v v'
  | _, _, .nil, i, _, _, e, _ => by cases i <;> cases e
  | _, _, .cons a _, 0, _, _, e, e' => by cases e; cases e'; exact a
  | _, _, .cons _ b, _+1, _, _, e, e' => AlikeE.get b e e'
/-- **Leave a form out, and what looks the same without it is treated the same.** -/
theorem same_look {S : Look} (G : S.Good) {ρ : Env} {p : Prog} {r : Val} (h : Ev ρ p r) : ∀ {ρ' r'},
    uses S.X p = false → (S.held → AlikeE S ρ ρ') → Ev ρ' p r' → Alike S r r' := by
  induction h with
  | var e =>
    intro ρ' r' u hρ k; cases k with | var e' => exact (hρ (G.var (by simpa [uses] using u))).get e e'
  | lam => intro ρ' r' u hρ k; cases k; simp only [uses, Bool.or_eq_false_iff] at u; exact .fn u.2 hρ
  | app _ _ _ i1 i2 i3 =>
    intro ρ' r' u hρ k; simp only [uses, Bool.or_eq_false_iff] at u
    cases k with | app a b c =>
    cases i1 u.1.2 hρ a with
    | hole q => exact absurd rfl (G.data _ _ q _ _)
    | fn hb hσ => exact i3 hb (fun hh => .cons (i2 u.2 hρ b) (hσ hh)) c
  | nil => intro ρ' r' _ _ k; cases k; exact .nil
  | cons _ _ i1 i2 =>
    intro ρ' r' u hρ k; simp only [uses, Bool.or_eq_false_iff] at u
    cases k with | cons a b => exact .pair (i1 u.1.2 hρ a) (i2 u.2 hρ b)
  | none _ _ i1 i2 =>
    intro ρ' r' u hρ k; simp only [uses, Bool.or_eq_false_iff, decide_eq_false_iff_not] at u
    cases k with
    | none a b => exact i2 u.1.2 hρ b
    | some a _ => cases i1 u.1.1.2 hρ a with | hole q => exact absurd q (G.split u.1.1.1 _ _)
  | some _ _ i1 i2 =>
    intro ρ' r' u hρ k; simp only [uses, Bool.or_eq_false_iff, decide_eq_false_iff_not] at u
    cases k with
    | none a _ => cases i1 u.1.1.2 hρ a with | hole q => exact absurd q (G.split u.1.1.1 _ _)
    | some a b =>
      cases i1 u.1.1.2 hρ a with
      | hole q => exact absurd q (G.split u.1.1.1 _ _)
      | pair c d => exact i2 u.2 (fun hh => .cons d (.cons c (hρ hh))) b
/-- Two programs that look the same as data, with answers that do not. -/
theorem needed {S : Look} (G : S.Good) {E : Prog} (I : Interprets E) (p p' : Prog) {d d' : Data}
    (hc : closedAt 0 p) (hc' : closedAt 0 p') (h : Ev .nil p d.toVal) (h' : Ev .nil p' d'.toVal)
    (hp : S.held → Alike S (rep p).toVal (rep p').toVal) (hd : ¬ Alike S d.toVal d'.toVal) : uses S.X E = true := by
  cases u : uses S.X E with
  | true => rfl
  | false =>
  have k := (I _ _ hc).2 h
  have k' := (I _ _ hc').2 h'
  cases k with | app a1 a2 a3 => cases a1 with | app b1 b2 b3 =>
  cases k' with | app c1 c2 c3 => cases c1 with | app d1 d2 d3 =>
  cases a2; cases c2
  cases b2.one (text_is _ _); cases d2.one (text_is _ _)
  cases same_look G b1 u (fun _ => .nil) d1 with
  | hole q => exact absurd rfl (G.data _ _ q _ _)
  | fn hb hσ =>
  cases same_look G b3 hb (fun hh => .cons (hp hh) (hσ hh)) d3 with
  | hole q => exact absurd rfl (G.data _ _ q _ _)
  | fn hc hτ => exact (hd (same_look G a3 hc (fun hh => .cons .nil (hτ hh)) c3)).elim
theorem var_needed {E : Prog} (I : Interprets E) : uses .var E = true := by
  refine needed (S := ⟨.var, fun _ _ => False, False⟩) ⟨fun h => absurd rfl h, fun _ _ _ h => h, fun _ _ h => h.elim⟩
    I .nil (.cons .nil .nil) (d := .nil) (d' := .pair .nil .nil) trivial ⟨trivial, trivial⟩ .nil (.cons .nil .nil)
    (fun h => h.elim) ?_
  intro h; cases h with | hole h => exact h
theorem split_needed {E : Prog} (I : Interprets E) : uses .split E = true := by
  let p : Prog := .app (.lam .nil) .nil
  let p' : Prog := .cons .nil .nil
  refine needed (S := ⟨.split, fun v v' => v = (rep p).toVal ∧ v' = (rep p').toVal, True⟩)
    ⟨fun _ => trivial, fun h => absurd rfl h, ?_⟩ I p p' (d := .nil) (d' := .pair .nil .nil)
    ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ (.app .lam .nil .nil) (.cons .nil .nil) (fun _ => .hole ⟨rfl, rfl⟩) ?_
  · rintro _ _ ⟨rfl, _⟩ b σ h; cases h
  · intro h; cases h with | hole h => cases h.1

/-! ## Growing -/
mutual
/-- No function in it uses the form `X`. -/
def Free (X : Kind) : Val → Prop
  | .nil => True | .pair x y => Free X x ∧ Free X y | .fn b ρ => uses X b = false ∧ FreeE X ρ
def FreeE (X : Kind) : Env → Prop | .nil => True | .cons v ρ => Free X v ∧ FreeE X ρ
end
theorem free_data {X : Kind} : ∀ d : Data, Free X d.toVal | .nil => trivial | .pair x y => ⟨free_data x, free_data y⟩
theorem free_get {X : Kind} : ∀ {ρ : Env} {i v}, FreeE X ρ → ρ.get i = some v → Free X v
  | .nil, i, _, _, e => by cases i <;> cases e
  | .cons _ _, 0, _, h, e => by cases e; exact h.1
  | .cons _ _, _+1, _, h, e => free_get h.2 e
theorem free_ev {X : Kind} {ρ : Env} {p : Prog} {r : Val} (h : Ev ρ p r) :
    uses X p = false → FreeE X ρ → Free X r := by
  induction h with
  | var e => exact fun _ hρ => free_get hρ e
  | lam => intro u hρ; simp only [uses, Bool.or_eq_false_iff] at u; exact ⟨u.2, hρ⟩
  | nil => exact fun _ _ => trivial
  | app _ _ _ i1 i2 i3 =>
    intro u hρ; simp only [uses, Bool.or_eq_false_iff] at u
    have q := i1 u.1.2 hρ; exact i3 q.1 ⟨i2 u.2 hρ, q.2⟩
  | cons _ _ i1 i2 => intro u hρ; simp only [uses, Bool.or_eq_false_iff] at u; exact ⟨i1 u.1.2 hρ, i2 u.2 hρ⟩
  | none _ _ _ i => intro u hρ; simp only [uses, Bool.or_eq_false_iff] at u; exact i u.1.2 hρ
  | some _ _ i1 i2 =>
    intro u hρ; simp only [uses, Bool.or_eq_false_iff] at u
    have q := i1 u.1.1.2 hρ; exact i2 u.2 ⟨q.2, q.1, hρ⟩
def Data.ht : Data → Nat | .nil => 0 | .pair x y => max x.ht y.ht + 1
/-- How much deeper than its variables a program without application can build. -/
def gr : Prog → Nat
  | .var _ => 0 | .nil => 0 | .lam b => gr b | .app _ _ => 0 | .cons a b => max (gr a) (gr b) + 1
  | .split c n p => gr c + max (gr n) (gr p)
mutual
def Val.ht : Val → Nat | .nil => 0 | .pair x y => max x.ht y.ht + 1 | .fn b ρ => ρ.ht + gr b
def Env.ht : Env → Nat | .nil => 0 | .cons v ρ => max v.ht ρ.ht
end
theorem ht_data : ∀ d : Data, d.toVal.ht = d.ht
  | .nil => rfl | .pair x y => by simp [Data.toVal, Val.ht, Data.ht, ht_data x, ht_data y]
theorem ht_get : ∀ {ρ : Env} {i v}, ρ.get i = some v → v.ht ≤ ρ.ht
  | .nil, i, _, e => by cases i <;> cases e
  | .cons _ _, 0, _, e => by cases e; simp only [Env.ht]; omega
  | .cons _ ρ, _+1, _, e => by have := ht_get (ρ := ρ) e; simp only [Env.ht]; omega
theorem app_free_ht {ρ : Env} {p : Prog} {r : Val} (h : Ev ρ p r) : uses .app p = false → r.ht ≤ ρ.ht + gr p := by
  induction h with
  | var e => intro _; have := ht_get e; simp only [gr]; omega
  | lam => intro _; simp [Val.ht, gr]
  | nil => intro _; simp [Val.ht]
  | app => intro u; simp [uses] at u
  | cons _ _ i1 i2 =>
    intro u; simp only [uses, Bool.or_eq_false_iff] at u
    have := i1 u.1.2; have := i2 u.2; simp only [Val.ht, gr]; omega
  | none _ _ _ i => intro u; simp only [uses, Bool.or_eq_false_iff] at u; have := i u.1.2; simp only [gr]; omega
  | some _ _ i1 i2 =>
    intro u; simp only [uses, Bool.or_eq_false_iff] at u
    have a := i1 u.1.1.2; have b := i2 u.2; simp only [Val.ht, Env.ht, gr] at a b ⊢; omega
mutual
/-- Pairs no deeper than `n`; in functions, no deeper than `m`. -/
def Low (m : Nat) : Nat → Val → Prop
  | _, .nil => True | n, .pair x y => ∃ k, n = k+1 ∧ Low m k x ∧ Low m k y | _, .fn _ ρ => LowE m ρ
def LowE (m : Nat) : Env → Prop | .nil => True | .cons v ρ => Low m m v ∧ LowE m ρ
end
theorem Low.mono {m : Nat} : ∀ {v : Val} {n n' : Nat}, n ≤ n' → Low m n v → Low m n' v
  | .nil, _, _, _, _ => by simp [Low]
  | .pair x y, n, n', h, q => by
    simp only [Low] at q ⊢; obtain ⟨k, rfl, a, b⟩ := q
    exact ⟨n'-1, by omega, Low.mono (by omega) a, Low.mono (by omega) b⟩
  | .fn _ _, _, _, _, q => by simpa only [Low] using q
theorem low_data {m : Nat} : ∀ {d : Data} {n : Nat}, Low m n d.toVal ↔ d.ht ≤ n
  | .nil, _ => by simp [Data.toVal, Low, Data.ht]
  | .pair x y, n => by
    simp only [Data.toVal, Low, Data.ht, low_data]
    exact ⟨fun ⟨k, a, b, c⟩ => by omega, fun h => ⟨n-1, by omega, by omega, by omega⟩⟩
theorem low_get {m : Nat} : ∀ {ρ : Env} {i v}, LowE m ρ → ρ.get i = some v → Low m m v
  | .nil, i, _, _, e => by cases i <;> cases e
  | .cons _ _, 0, _, h, e => by simp only [LowE] at h; cases e; exact h.1
  | .cons _ _, _+1, _, h, e => by simp only [LowE] at h; exact low_get h.2 e
theorem cons_free_low {m : Nat} {ρ : Env} {p : Prog} {r : Val} (h : Ev ρ p r) :
    uses .cons p = false → FreeE .cons ρ → LowE m ρ → Low m m r := by
  induction h with
  | var e => exact fun _ _ hρ => low_get hρ e
  | lam => intro _ _ hρ; simpa only [Low] using hρ
  | nil => intro _ _ _; simp [Low]
  | app h1 h2 _ i1 i2 i3 =>
    intro u f hρ; simp only [uses, Bool.or_eq_false_iff] at u
    have q := i1 u.1.2 f hρ; have fq := free_ev h1 u.1.2 f
    simp only [Low] at q
    exact i3 fq.1 ⟨free_ev h2 u.2 f, fq.2⟩ (by simp only [LowE]; exact ⟨i2 u.2 f hρ, q⟩)
  | cons => intro u; simp [uses] at u
  | none _ _ _ i => intro u f hρ; simp only [uses, Bool.or_eq_false_iff] at u; exact i u.1.2 f hρ
  | some h1 _ i1 i2 =>
    intro u f hρ; simp only [uses, Bool.or_eq_false_iff] at u
    have q := i1 u.1.1.2 f hρ; have fq := free_ev h1 u.1.1.2 f
    simp only [Low] at q; obtain ⟨k, hk, a, b⟩ := q
    exact i2 u.2 ⟨fq.2, fq.1, f⟩ (by simp only [LowE]; exact ⟨b.mono (by omega), a.mono (by omega), hρ⟩)
def nest : Nat → Prog | 0 => .var 0 | m+1 => .cons (nest m) .nil
def nestD : Nat → Data → Data | 0, d => d | m+1, d => .pair (nestD m d) .nil
/-- Some programs have answers deeper than themselves, by as much as you like: here a
function that adds `m` pairs is used three times. -/
theorem deep_program (k : Nat) : ∃ (p : Prog) (d : Data), closedAt 0 p ∧ Ev .nil p d.toVal ∧ (rep p).ht + k < d.ht := by
  have e : ∀ m (d : Data) ρ, Ev (.cons d.toVal ρ) (nest m) (nestD m d).toVal := by
    intro m d ρ; induction m with
    | zero => exact .var rfl
    | succ m ih => exact .cons ih .nil
  have c : ∀ m, closedAt 1 (nest m) := by
    intro m; induction m with
    | zero => simp [nest, closedAt]
    | succ m ih => exact ⟨ih, trivial⟩
  have h : ∀ m (d : Data), (nestD m d).ht = d.ht + m := by
    intro m d; induction m with
    | zero => rfl
    | succ m ih => simp only [nestD, Data.ht, ih]; omega
  have h' : ∀ m, (rep (nest m)).ht ≤ 2*m + 4 := by
    intro m; induction m with
    | zero => simp [nest, rep, repVar, Data.ht]
    | succ m ih => simp only [nest, rep, tag, Data.ht]; omega
  let m := k + 20
  let f3 : Prog := .app (.var 0) (.app (.var 0) (.app (.var 0) .nil))
  refine ⟨.app (.lam f3) (.lam (nest m)), nestD m (nestD m (nestD m .nil)), ⟨?_, c m⟩, ?_, ?_⟩
  · simp [f3, closedAt]
  · exact .app .lam .lam (.app (.var rfl) (.app (.var rfl) (.app (.var rfl) .nil (e m .nil _)) (e m _ _)) (e m _ _))
  · have := h' m
    simp only [f3, rep, repVar, tag, Data.ht, h]; omega
section
variable {E : Prog}
theorem app_needed (I : Interprets E) : uses .app E = true := by
  cases u : uses .app E with
  | true => rfl
  | false =>
    obtain ⟨p, d, hc, h, k⟩ := deep_program (gr E)
    cases (I p d hc).2 h with | app a1 a2 a3 => cases a1 with | app b1 b2 b3 =>
    cases a2; cases b2.one (text_is _ _)
    have f := free_ev b1 u trivial
    have f' := free_ev b3 f.1 ⟨free_data _, f.2⟩
    have l1 := app_free_ht b1 u
    have l2 := app_free_ht b3 f.1
    have l3 := app_free_ht a3 f'.1
    simp only [Val.ht, Env.ht, ht_data] at l1 l2 l3
    omega
theorem cons_needed (I : Interprets E) : uses .cons E = true := by
  cases u : uses .cons E with
  | true => rfl
  | false =>
    obtain ⟨p, d, hc, h, k⟩ := deep_program 0
    cases (I p d hc).2 h with | app a1 a2 a3 => cases a1 with | app b1 b2 b3 =>
    cases a2; cases b2.one (text_is _ _)
    have f := free_ev b1 u trivial
    have f' := free_ev b3 f.1 ⟨free_data _, f.2⟩
    have l1 := cons_free_low (m := (rep p).ht) b1 u trivial (by simp [LowE])
    simp only [Low] at l1
    have l2 := cons_free_low b3 f.1 ⟨free_data _, f.2⟩ (by simp only [LowE]; exact ⟨low_data.2 (Nat.le_refl _), l1⟩)
    simp only [Low] at l2
    have l3 := low_data.1 (cons_free_low a3 f'.1 ⟨trivial, f'.2⟩ (by simp only [LowE]; exact ⟨by simp [Low], l2⟩))
    omega
mutual
def FnFree : Val → Prop | .nil => True | .pair x y => FnFree x ∧ FnFree y | .fn _ _ => False
def FnFreeE : Env → Prop | .nil => True | .cons v ρ => FnFree v ∧ FnFreeE ρ
end
theorem no_lam {ρ : Env} {p : Prog} {r : Val} (h : Ev ρ p r) : uses .lam p = false → FnFreeE ρ → FnFree r := by
  have get : ∀ {ρ : Env} {i v}, FnFreeE ρ → ρ.get i = some v → FnFree v := by
    intro ρ i; induction i generalizing ρ with
    | zero => intro v h e; cases ρ with | nil => cases e | cons _ _ => cases e; exact h.1
    | succ i ih => intro v h e; cases ρ with | nil => cases e | cons _ _ => exact ih h.2 e
  induction h with
  | var e => exact fun _ hρ => get hρ e
  | lam => intro u; simp [uses] at u
  | nil => exact fun _ _ => trivial
  | app _ _ _ i1 _ _ => intro u hρ; simp only [uses, Bool.or_eq_false_iff] at u; exact (i1 u.1.2 hρ).elim
  | cons _ _ i1 i2 => intro u hρ; simp only [uses, Bool.or_eq_false_iff] at u; exact ⟨i1 u.1.2 hρ, i2 u.2 hρ⟩
  | none _ _ _ i => intro u hρ; simp only [uses, Bool.or_eq_false_iff] at u; exact i u.1.2 hρ
  | some _ _ i1 i2 =>
    intro u hρ; simp only [uses, Bool.or_eq_false_iff] at u
    have q := i1 u.1.1.2 hρ; exact i2 u.2 ⟨q.2, q.1, hρ⟩
theorem lam_needed (I : Interprets E) : uses .lam E = true := by
  cases u : uses .lam E with
  | true => rfl
  | false => cases (I .nil .nil trivial).2 .nil with | app a1 _ _ => cases a1 with
             | app b1 _ _ => exact (no_lam b1 u trivial).elim
/-- **An interpreter for the language, written in it, uses every form but perhaps `nil`**
(which it could find in what it is given). -/
theorem five_needed (I : Interprets E) : ∀ k : Kind, k ≠ .nil → uses k E = true
  | .var, _ => var_needed I | .lam, _ => lam_needed I | .app, _ => app_needed I
  | .cons, _ => cons_needed I | .split, _ => split_needed I | .nil, h => absurd rfl h
end
mutual
/-- No nil in it anywhere. -/
def Bare : Val → Prop | .nil => False | .pair x y => Bare x ∧ Bare y | .fn b ρ => uses .nil b = false ∧ BareE ρ
def BareE : Env → Prop | .nil => True | .cons v ρ => Bare v ∧ BareE ρ
end
/-- **Without `nil`, a program by itself gives no data.** Plain lambda calculus is a case: it has
nothing to show. -/
theorem nothing_to_show {p : Prog} (u : uses .nil p = false) (d : Data) : ¬ Ev .nil p d.toVal := by
  have get : ∀ {ρ : Env} {i v}, BareE ρ → ρ.get i = some v → Bare v := by
    intro ρ i; induction i generalizing ρ with
    | zero => intro v h e; cases ρ with | nil => cases e | cons _ _ => cases e; exact h.1
    | succ i ih => intro v h e; cases ρ with | nil => cases e | cons _ _ => exact ih h.2 e
  have go : ∀ {ρ p r}, Ev ρ p r → uses .nil p = false → BareE ρ → Bare r := by
    intro ρ p r h
    induction h with
    | var e => exact fun _ hρ => get hρ e
    | lam => intro u hρ; simp only [uses, Bool.or_eq_false_iff] at u; exact ⟨u.2, hρ⟩
    | nil => intro u; simp [uses] at u
    | app _ _ _ i1 i2 i3 =>
      intro u hρ; simp only [uses, Bool.or_eq_false_iff] at u
      have q := i1 u.1.2 hρ; exact i3 q.1 ⟨i2 u.2 hρ, q.2⟩
    | cons _ _ i1 i2 => intro u hρ; simp only [uses, Bool.or_eq_false_iff] at u; exact ⟨i1 u.1.2 hρ, i2 u.2 hρ⟩
    | none _ _ _ i => intro u hρ; simp only [uses, Bool.or_eq_false_iff] at u; exact i u.1.2 hρ
    | some _ _ i1 i2 =>
      intro u hρ; simp only [uses, Bool.or_eq_false_iff] at u
      have q := i1 u.1.1.2 hρ; exact i2 u.2 ⟨q.2, q.1, hρ⟩
  have data : ∀ d : Data, ¬ Bare d.toVal := fun d => by
    induction d with | nil => exact id | pair x y i _ => exact fun h => i h.1
  exact fun h => data d (go h u trivial)

/-! ## Equals for equals -/
def Same (p q : Prog) : Prop := ∀ ρ r, Ev ρ p r ↔ Ev ρ q r
def SameFn (b : Prog) (ρ : Env) (b' : Prog) (ρ' : Env) : Prop := ∀ w r, Ev (.cons w ρ) b r ↔ Ev (.cons w ρ') b' r
/-- `q` is `p` with some parts exchanged for the same. -/
inductive Exch : Prog → Prog → Prop
  | var {n} : Exch (.var n) (.var n)
  | lam {b b'} : Exch b b' → Exch (.lam b) (.lam b')
  | app {f f' x x'} : Exch f f' → Exch x x' → Exch (.app f x) (.app f' x')
  | nil : Exch .nil .nil
  | cons {a a' b b'} : Exch a a' → Exch b b' → Exch (.cons a b) (.cons a' b')
  | split {c c' n n' p p'} : Exch c c' → Exch n n' → Exch p p' → Exch (.split c n p) (.split c' n' p')
  | same {p m q} : Exch p m → Same m q → Exch p q
theorem Exch.refl : ∀ p, Exch p p
  | .var _ => .var | .lam b => .lam (refl b) | .app f x => .app (refl f) (refl x) | .nil => .nil
  | .cons a b => .cons (refl a) (refl b) | .split c n p => .split (refl c) (refl n) (refl p)
mutual
inductive VX : Val → Val → Prop
  | nil : VX .nil .nil
  | pair {x y x' y'} : VX x x' → VX y y' → VX (.pair x y) (.pair x' y')
  | fn {b b' ρ ρ'} : Exch b b' → EX ρ ρ' → VX (.fn b ρ) (.fn b' ρ')
  | same {v b ρ b' ρ'} : VX v (.fn b ρ) → SameFn b ρ b' ρ' → VX v (.fn b' ρ')
inductive EX : Env → Env → Prop
  | nil : EX .nil .nil
  | cons {v v' ρ ρ'} : VX v v' → EX ρ ρ' → EX (.cons v ρ) (.cons v' ρ')
end
theorem VX.fn_l {v : Val} {b : Prog} {ρ : Env} (h : VX v (.fn b ρ)) : ∃ b' ρ', v = .fn b' ρ' := by
  generalize e : Val.fn b ρ = u at h
  induction h using VX.rec (motive_2 := fun _ _ _ => True) generalizing b ρ with
  | fn => exact ⟨_, _, rfl⟩ | same _ _ i => exact i rfl | nil => cases e | pair => cases e
  | _ => trivial
theorem VX.nil_l {v : Val} (h : VX .nil v) : v = .nil := by
  cases h with | nil => rfl | same q _ => obtain ⟨_, _, e⟩ := q.fn_l; cases e
theorem VX.pair_l {x y v : Val} (h : VX (.pair x y) v) : ∃ x' y', v = .pair x' y' ∧ VX x x' ∧ VX y y' := by
  cases h with | pair a b => exact ⟨_, _, rfl, a, b⟩ | same q _ => obtain ⟨_, _, e⟩ := q.fn_l; cases e
theorem VX.data : ∀ {d : Data} {v}, VX d.toVal v → v = d.toVal
  | .nil, _, h => h.nil_l
  | .pair _ _, _, h => by obtain ⟨_, _, rfl, a, b⟩ := VX.pair_l h; rw [data a, data b]; rfl
mutual
theorem VX.self : ∀ v : Val, VX v v
  | .nil => .nil | .pair x y => .pair (VX.self x) (VX.self y) | .fn b ρ => .fn (.refl b) (EX.self ρ)
theorem EX.self : ∀ ρ : Env, EX ρ ρ | .nil => .nil | .cons v ρ => .cons (VX.self v) (EX.self ρ)
end
theorem EX.get : ∀ {ρ ρ' : Env}, EX ρ ρ' → ∀ {i v}, ρ.get i = some v → ∃ v', ρ'.get i = some v' ∧ VX v v'
  | _, _, .nil, i, _, e => by cases i <;> cases e
  | _, _, .cons a _, 0, _, e => by cases e; exact ⟨_, rfl, a⟩
  | _, _, .cons _ b, _+1, _, e => EX.get b e
/-- The last piece of `Exch`, with exchanges of the whole set aside. -/
inductive Top : Prog → Prog → Prop
  | var {n} : Top (.var n) (.var n)
  | lam {b b'} : Exch b b' → Top (.lam b) (.lam b')
  | app {f f' x x'} : Exch f f' → Exch x x' → Top (.app f x) (.app f' x')
  | nil : Top .nil .nil
  | cons {a a' b b'} : Exch a a' → Exch b b' → Top (.cons a b) (.cons a' b')
  | split {c c' n n' p p'} : Exch c c' → Exch n n' → Exch p p' → Top (.split c n p) (.split c' n' p')
theorem Exch.top {p q : Prog} (h : Exch p q) : ∃ m, Top p m ∧ ∀ ρ r, Ev ρ m r → Ev ρ q r := by
  induction h with
  | var => exact ⟨_, .var, fun _ _ => id⟩
  | lam a => exact ⟨_, .lam a, fun _ _ => id⟩
  | app a b => exact ⟨_, .app a b, fun _ _ => id⟩
  | nil => exact ⟨_, .nil, fun _ _ => id⟩
  | cons a b => exact ⟨_, .cons a b, fun _ _ => id⟩
  | split a b c => exact ⟨_, .split a b c, fun _ _ => id⟩
  | same _ s i => obtain ⟨m, t, k⟩ := i; exact ⟨m, t, fun ρ r h => (s ρ r).1 (k ρ r h)⟩
theorem exchanged {ρ : Env} {p : Prog} {r : Val} (h : Ev ρ p r) :
    ∀ {p' ρ'}, Exch p p' → EX ρ ρ' → ∃ r', Ev ρ' p' r' ∧ VX r r' := by
  induction h with
  | var e =>
    intro p' ρ' a hρ; obtain ⟨m, t, k⟩ := a.top; cases t
    obtain ⟨v', e', s⟩ := hρ.get e; exact ⟨v', k _ _ (.var e'), s⟩
  | lam =>
    intro p' ρ' a hρ; obtain ⟨m, t, k⟩ := a.top; cases t with | lam a => exact ⟨_, k _ _ .lam, .fn a hρ⟩
  | nil => intro p' ρ' a hρ; obtain ⟨m, t, k⟩ := a.top; cases t; exact ⟨_, k _ _ .nil, .nil⟩
  | cons _ _ i1 i2 =>
    intro p' ρ' a hρ; obtain ⟨m, t, k⟩ := a.top; cases t with | cons a b =>
    obtain ⟨_, q1, s1⟩ := i1 a hρ; obtain ⟨_, q2, s2⟩ := i2 b hρ
    exact ⟨_, k _ _ (.cons q1 q2), .pair s1 s2⟩
  | none _ _ i1 i2 =>
    intro p' ρ' a hρ; obtain ⟨m, t, k⟩ := a.top; cases t with | split a b c =>
    obtain ⟨_, q1, s1⟩ := i1 a hρ; cases s1.nil_l
    obtain ⟨_, q2, s2⟩ := i2 b hρ; exact ⟨_, k _ _ (.none q1 q2), s2⟩
  | some _ _ i1 i2 =>
    intro p' ρ' a hρ; obtain ⟨m, t, k⟩ := a.top; cases t with | split a b c =>
    obtain ⟨_, q1, s1⟩ := i1 a hρ; obtain ⟨_, _, rfl, sx, sy⟩ := s1.pair_l
    obtain ⟨_, q2, s2⟩ := i2 c (.cons sy (.cons sx hρ)); exact ⟨_, k _ _ (.some q1 q2), s2⟩
  | @app ρ f x bb σ w r _ _ _ i1 i2 i3 =>
    intro p' ρ' a hρ; obtain ⟨m, t, k⟩ := a.top; cases t with | app a b =>
    obtain ⟨_, q1, s1⟩ := i1 a hρ; obtain ⟨w', q2, s2⟩ := i2 b hρ
    have key : ∀ {v v'}, VX v v' → v = .fn bb σ → ∃ b' σ', v' = .fn b' σ' ∧ ∃ r', Ev (.cons w' σ') b' r' ∧ VX r r' := by
      intro v v' h
      induction h using VX.rec (motive_2 := fun _ _ _ => True) with
      | fn a c _ => intro e; cases e; exact ⟨_, _, rfl, i3 a (.cons s2 c)⟩
      | same _ s i => intro e; obtain ⟨_, _, e', r', q, z⟩ := i e; cases e'; exact ⟨_, _, rfl, r', (s _ _).1 q, z⟩
      | nil => intro e; cases e
      | pair => intro e; cases e
      | _ => trivial
    obtain ⟨_, _, rfl, r', q3, s3⟩ := key s1 rfl
    exact ⟨r', k _ _ (.app q1 q2 q3), s3⟩
/-- A program with a hole. -/
inductive Ctx
  | hole | lam (c : Ctx) | appL (c : Ctx) (x : Prog) | appR (f : Prog) (c : Ctx) | consL (c : Ctx) (b : Prog)
  | consR (a : Prog) (c : Ctx) | splitC (c : Ctx) (n p : Prog) | splitN (c : Prog) (n : Ctx) (p : Prog)
  | splitP (c n : Prog) (p : Ctx)
def Ctx.fill : Ctx → Prog → Prog
  | .hole, q => q | .lam c, q => .lam (c.fill q) | .appL c x, q => .app (c.fill q) x | .appR f c, q => .app f (c.fill q)
  | .consL c b, q => .cons (c.fill q) b | .consR a c, q => .cons a (c.fill q) | .splitC c n p, q => .split (c.fill q) n p
  | .splitN c n p, q => .split c (n.fill q) p | .splitP c n p, q => .split c n (p.fill q)
theorem Ctx.exch {p q : Prog} (h : Same p q) : ∀ C : Ctx, Exch (C.fill p) (C.fill q)
  | .hole => .same (.refl p) h | .lam c => .lam (exch h c) | .appL c x => .app (exch h c) (.refl x)
  | .appR f c => .app (.refl f) (exch h c) | .consL c b => .cons (exch h c) (.refl b)
  | .consR a c => .cons (.refl a) (exch h c) | .splitC c n p => .split (exch h c) (.refl n) (.refl p)
  | .splitN c n p => .split (.refl c) (exch h n) (.refl p) | .splitP c n p => .split (.refl c) (.refl n) (exch h p)
/-- **Equals may be put for equals**, anywhere in any program. -/
theorem equals_for_equals {p q : Prog} (h : Same p q) (C : Ctx) (d : Data) :
    Ev .nil (C.fill p) d.toVal ↔ Ev .nil (C.fill q) d.toVal := by
  have one : ∀ {p q}, Same p q → Ev .nil (C.fill p) d.toVal → Ev .nil (C.fill q) d.toVal := fun h k => by
    obtain ⟨r, a, b⟩ := exchanged k (C.exch h) .nil; rwa [b.data] at a
  exact ⟨one h, one fun ρ r => (h ρ r).symm⟩
/-- **No program can tell apart two functions that give the same on every argument.** -/
theorem functions_alike {b b' : Prog} {ρ ρ' : Env} (h : SameFn b ρ b' ρ') (P : Prog) (d : Data) :
    Ev (.cons (.fn b ρ) .nil) P d.toVal ↔ Ev (.cons (.fn b' ρ') .nil) P d.toVal := by
  have one : ∀ {b b' ρ ρ'}, SameFn b ρ b' ρ' → Ev (.cons (.fn b ρ) .nil) P d.toVal →
      Ev (.cons (.fn b' ρ') .nil) P d.toVal := fun h k => by
    obtain ⟨r, a, c⟩ := exchanged k (.refl P) (.cons (.same (.self _) h) .nil); rwa [c.data] at a
  exact ⟨one h, one fun w r => (h w r).symm⟩
/-- **So no program turns a function into its text.** Variable 0 of `P` is the function. -/
theorem no_quoting : ¬ ∃ P : Prog, ∀ b : Prog, closedAt 1 b → Ev (.cons (.fn b .nil) .nil) P (rep b).toVal := by
  rintro ⟨P, h⟩
  have s : SameFn (.var 0) .nil (.app (.lam (.var 0)) (.var 0)) .nil := by
    intro w r
    constructor
    · intro h; cases h with | var e => cases e; exact .app .lam (.var rfl) (.var rfl)
    · intro h; cases h with | app a b c => cases a; cases b with | var e => cases e; cases c with | var e => cases e; exact .var rfl
  have h1 := (functions_alike s P (rep (.var 0))).1 (h _ (by simp [closedAt]))
  have h2 := h1.one (h (.app (.lam (.var 0)) (.var 0)) (by simp [closedAt]))
  cases h2

#print axioms five_needed
#print axioms nothing_to_show
#print axioms equals_for_equals
#print axioms functions_alike
#print axioms no_quoting
end Kamea.Small
