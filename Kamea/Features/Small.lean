import Kamea.Features.Basic
import Kamea.Small.Values

/-!
# The six forms have the features

`small_finite` takes the interpreter that is there; `SmallForms.finite_by_forms`, in the next
file, does without it.
-/

namespace Kamea.Features

section SmallI
open Kamea.Small Kamea.Small.Values
theorem sm_made {f w r} : Made f → Made w → App f w r → Made r := by
  rintro ⟨p, c, h⟩ ⟨q, e, k⟩ ⟨b, σ, rfl, l⟩; exact ⟨.app p q, ⟨c, e⟩, .app h k l⟩
theorem sm_dat (d : Data) : Made d.toVal := ⟨text d, text_closed _ _, text_is _ _⟩
theorem sm_inj : ∀ {d d' : Data}, d.toVal = d'.toVal → d = d'
  | .nil, .nil, _ => rfl
  | .nil, .pair _ _, h => by cases h
  | .pair _ _, .nil, h => by cases h
  | .pair _ _, .pair _ _, h => by injection h with h1 h2; rw [sm_inj h1, sm_inj h2]
/-- The six forms. -/
def small : Lang where
  V := {v : Val // Made v}
  App f x r := App f.1 x.1 r.1
  one h k := Subtype.ext (h.one k)
  k := ⟨_, ⟨kP, by simp [kP, closedAt], .lam⟩⟩
  s := ⟨_, ⟨sP, by simp [sP, closedAt], .lam⟩⟩
  k_is x := by
    have h : App (.fn (.lam (.var 1)) .nil) x.1 (.fn (.var 1) (.cons x.1 .nil)) := ⟨_, _, rfl, .lam⟩
    refine ⟨⟨_, sm_made ⟨kP, by simp [kP, closedAt], .lam⟩ x.2 h⟩, h, fun y r => ⟨?_, ?_⟩⟩
    · rintro ⟨b, σ, e, h⟩; cases e; cases h with | var e => exact Subtype.ext (Option.some.inj e).symm
    · rintro rfl; exact ⟨_, _, rfl, .var rfl⟩
  s_is f := by
    have ms : Made (.fn (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))))) .nil) :=
      ⟨sP, by simp [sP, closedAt], .lam⟩
    have h : App _ f.1 (.fn (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))) (.cons f.1 .nil)) := ⟨_, _, rfl, .lam⟩
    refine ⟨⟨_, sm_made ms f.2 h⟩, h, fun g => ?_⟩
    have h' : App _ g.1 (.fn (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))) (.cons g.1 (.cons f.1 .nil))) := ⟨_, _, rfl, .lam⟩
    refine ⟨⟨_, sm_made (sm_made ms f.2 h) g.2 h'⟩, h', fun x r => ⟨?_, ?_⟩⟩
    · rintro ⟨b, σ, e, h⟩; cases e
      cases h with | app h1 h2 h3 =>
      cases h1 with | app a1 b1 c1 => cases h2 with | app a2 b2 c2 =>
      cases a1 with | var e1 => cases b1 with | var e2 => cases a2 with | var e3 => cases b2 with | var e4 =>
      injection e1 with e1; injection e2 with e2; injection e3 with e3; injection e4 with e4; subst e2; subst e4
      have q1 : App f.1 x.1 _ := ⟨_, _, e1, c1⟩
      have q2 : App g.1 x.1 _ := ⟨_, _, e3, c2⟩
      exact ⟨⟨_, sm_made f.2 x.2 q1⟩, ⟨_, sm_made g.2 x.2 q2⟩, q1, q2, ⟨_, _, rfl, h3⟩⟩
    · rintro ⟨a, b, ⟨_, _, e1, h1⟩, ⟨_, _, e2, h2⟩, ⟨_, _, e3, h3⟩⟩
      exact ⟨_, _, rfl, .app (.app (.var (congrArg some e1)) (.var rfl) (e3 ▸ h1)) (.app (.var (congrArg some e2)) (.var rfl) h2) h3⟩
  D := Data
  dat d := ⟨d.toVal, sm_dat d⟩
  dat_inj h := sm_inj (congrArg Subtype.val h)
  nil := .nil
  pair := .pair
  nil_ne := by simp
  join := by
    have m : Made (.fn (.lam (.cons (.var 1) (.var 0))) .nil) := ⟨.lam (.lam (.cons (.var 1) (.var 0))), by simp [closedAt], .lam⟩
    refine ⟨⟨_, m⟩, fun x y => ?_⟩
    have h : App (.fn (.lam (.cons (.var 1) (.var 0))) .nil) x.toVal (.fn (.cons (.var 1) (.var 0)) (.cons x.toVal .nil)) := ⟨_, _, rfl, .lam⟩
    exact ⟨⟨_, sm_made m (sm_dat x) h⟩, h, ⟨_, _, rfl, .cons (.var rfl) (.var rfl)⟩⟩
  split a g := by
    obtain ⟨pa, ca, ha⟩ := a.2; obtain ⟨pg, cg, hg⟩ := g.2
    let b : Prog := .split (.var 0) (.var 2) (.app (.app (.var 3) (.var 1)) (.var 0))
    refine ⟨⟨.fn b (.cons g.1 (.cons a.1 .nil)), .app (.app (.lam (.lam (.lam b))) pa) pg, by simp [b, closedAt, ca, cg],
      .app (.app .lam ha .lam) hg .lam⟩, ⟨_, _, rfl, .none (.var rfl) (.var rfl)⟩, fun x y r => ?_⟩
    rintro ⟨h, ⟨_, _, e, k⟩, ⟨_, _, e', k'⟩⟩
    exact ⟨_, _, rfl, .some (.var rfl) (.app (.app (.var (congrArg some e)) (.var rfl) (e' ▸ k)) (.var rfl) k')⟩

/-- Likeness here is that of `Kamea/Small/Values.lean`. -/
theorem small_alike {v w : small.V} : small.Alike v w ↔ Values.Alike v.1 w.1 := by
  constructor
  · intro h
    have see : ∀ (P : Prog) (d : Data), closedAt 1 P → (Ev (.cons v.1 .nil) P d.toVal ↔ Ev (.cons w.1 .nil) P d.toVal) := fun P d c => by
      have q := h ⟨.fn P .nil, .lam P, c, .lam⟩ d
      exact ⟨fun k => by obtain ⟨_, _, e, k⟩ := q.1 ⟨_, _, rfl, k⟩; cases e; exact k,
        fun k => by obtain ⟨_, _, e, k⟩ := q.2 ⟨_, _, rfl, k⟩; cases e; exact k⟩
    refine ⟨see, fun P c => ?_⟩
    have q := see (.app (.lam .nil) P) .nil ⟨trivial, c⟩
    exact ⟨fun ⟨r, k⟩ => by cases q.1 (.app .lam k .nil) with | app _ k _ => exact ⟨_, k⟩,
      fun ⟨r, k⟩ => by cases q.2 (.app .lam k .nil) with | app _ k _ => exact ⟨_, k⟩⟩
  · have one : ∀ {v w : small.V}, Values.Alike v.1 w.1 → ∀ q d, small.App q v (small.dat d) → small.App q w (small.dat d) := by
      intro v w a q d h
      obtain ⟨r, k, z⟩ := app_alike q.2 q.2 v.2 w.2 (.refl _) a h
      have e := (z.data d).1 rfl; subst e; exact k
    exact fun a q d => ⟨one a q d, one a.symm q d⟩
/-- Finitely many beginnings. This first proof takes the interpreter that is there. -/
theorem small_finite : small.Finite := by
  refine ⟨[⟨readerV, reader_made⟩], fun v => ?_⟩
  obtain ⟨p, c, h⟩ := v.2
  obtain ⟨r, k, a⟩ := read_text ⟨p, _, rfl, c, h, .refl _⟩
  have k' : small.App ⟨readerV, reader_made⟩ (small.dat (rep p)) ⟨r, sm_made reader_made (sm_dat _) k⟩ := k
  exact ⟨_, .call (.prim (by simp)) (.dat (rep p)) k', small_alike.2 a⟩
/-- The text of `Kamea/Small/Values.lean` is a most general way. -/
theorem small_text : small.MostGeneral fun t v => Values.Text t v.1 := by
  have like : ∀ {t} {v w : small.V}, Values.Text t v.1 → small.Alike v w → Values.Text t w.1 :=
    fun ⟨p, x, a, b, c, d⟩ h => ⟨p, x, a, b, c, (small_alike.1 h).symm.trans d⟩
  refine (Lang.general_iff (L := small) (W := fun t v => Values.Text t v.1) like).2 ⟨⟨⟨_, reader_made⟩, fun t v h => ?_⟩, fun v => ?_, ⟨⟨writerV, writer, writer_closed, .app .lam .lam .lam⟩, fun d => ⟨rep (text d), (data_written d).1, show Values.Text (rep (text d)) d.toVal from (data_written d).2⟩⟩, ?_⟩
  · obtain ⟨r, k, a⟩ := read_text h; exact ⟨⟨r, sm_made reader_made (sm_dat _) k⟩, k, small_alike.2 a⟩
  · obtain ⟨p, c, h⟩ := v.2; exact ⟨_, p, _, rfl, c, h, .refl _⟩
  · let b : Prog := .cons (text (tag 2)) (.cons (.var 1) (.var 0))
    have m : Made (.fn (.lam b) .nil) := ⟨.lam (.lam b), by simp [b, closedAt, text_closed], .lam⟩
    refine ⟨⟨_, m⟩, fun t u f w r h1 h2 h3 => ⟨_, ?_, text_call f.2 w.2 h1 h2 h3⟩⟩
    have h : App (.fn (.lam b) .nil) t.toVal (.fn b (.cons t.toVal .nil)) := ⟨_, _, rfl, .lam⟩
    exact ⟨⟨_, sm_made m (sm_dat t) h⟩, h, ⟨_, _, rfl, .cons (text_is _ _) (.cons (.var rfl) (.var rfl))⟩⟩

mutual
def Good : Val → Prop | .nil => True | .pair x y => Good x ∧ Good y | .fn b ρ => closedAt (ρ.len+1) b ∧ GoodE ρ
def GoodE : Env → Prop | .nil => True | .cons v ρ => Good v ∧ GoodE ρ
end
theorem GoodE.get : ∀ {ρ : Env} {i v}, GoodE ρ → ρ.get i = some v → Good v
  | .nil, _, _, _, e => by cases e
  | .cons _ _, 0, _, h, e => by cases e; exact h.1
  | .cons _ _, _+1, _, h, e => GoodE.get h.2 e
theorem Good.ev {ρ p r} (h : Ev ρ p r) : GoodE ρ → closedAt ρ.len p → Good r := by
  induction h with
  | var e => exact fun g _ => g.get e
  | lam => exact fun g c => ⟨c, g⟩
  | nil => exact fun _ _ => trivial
  | app _ _ _ i1 i2 i3 => exact fun g c => i3 ⟨i2 g c.2, (i1 g c.1).2⟩ (i1 g c.1).1
  | cons _ _ i1 i2 => exact fun g c => ⟨i1 g c.1, i2 g c.2⟩
  | none _ _ _ i2 => exact fun g c => i2 g c.2.1
  | some _ _ i1 i2 => exact fun g c => i2 ⟨(i1 g c.1).2, (i1 g c.1).1, g⟩ c.2.2
theorem made_good {v} : Made v → Good v := fun ⟨_, c, h⟩ => Good.ev h trivial c
mutual
theorem good_made : ∀ {v}, Good v → Made v
  | .nil, _ => ⟨.nil, trivial, .nil⟩
  | .pair _ _, h => by
    obtain ⟨p, c, e⟩ := good_made h.1; obtain ⟨q, d, k⟩ := good_made h.2; exact ⟨.cons p q, ⟨c, d⟩, .cons e k⟩
  | .fn _ _, h => goodE_made h.2 h.1
theorem goodE_made : ∀ {ρ b}, GoodE ρ → closedAt (ρ.len+1) b → Made (.fn b ρ)
  | .nil, b, _, c => ⟨.lam b, c, .lam⟩
  | .cons _ _, b, h, c => sm_made (goodE_made (b := .lam b) h.2 c) (good_made h.1) ⟨_, _, rfl, .lam⟩
end
/-- Answers nothing, whatever it is called on. -/
def Dead (b : Prog) (ρ : Env) : Prop := ∀ w r, Good w → ¬ Ev (.cons w ρ) b r
mutual
/-- A function that never answers lies below everything. -/
inductive Ld : Val → Val → Prop
  | dead {b ρ v} : Dead b ρ → Ld (.fn b ρ) v
  | nil : Ld .nil .nil
  | pair {x y x' y'} : Ld x x' → Ld y y' → Ld (.pair x y) (.pair x' y')
  | fn {b ρ ρ'} : LdE ρ ρ' → Ld (.fn b ρ) (.fn b ρ')
inductive LdE : Env → Env → Prop
  | nil : LdE .nil .nil
  | cons {v w ρ ρ'} : Ld v w → LdE ρ ρ' → LdE (.cons v ρ) (.cons w ρ')
end
mutual
theorem Ld.refl : ∀ v, Ld v v
  | .nil => .nil | .pair x y => .pair (Ld.refl x) (Ld.refl y) | .fn _ ρ => .fn (LdE.refl ρ)
theorem LdE.refl : ∀ ρ, LdE ρ ρ
  | .nil => .nil | .cons v ρ => .cons (Ld.refl v) (LdE.refl ρ)
end
theorem LdE.get : ∀ {ρ ρ'}, LdE ρ ρ' → ∀ {i v}, ρ.get i = some v → ∃ v', ρ'.get i = some v' ∧ Ld v v'
  | _, _, .cons a _, 0, _, e => by cases e; exact ⟨_, rfl, a⟩
  | _, _, .cons _ b, _+1, _, e => LdE.get b e
theorem Ld.go {ρ p r} (h : Ev ρ p r) : GoodE ρ → closedAt ρ.len p → ∀ {ρ'}, LdE ρ ρ' → ∃ r', Ev ρ' p r' ∧ Ld r r' := by
  induction h with
  | var e => intro _ _ ρ' k; obtain ⟨v, a, b⟩ := k.get e; exact ⟨v, .var a, b⟩
  | lam => exact fun _ _ _ k => ⟨_, .lam, .fn k⟩
  | nil => exact fun _ _ _ _ => ⟨_, .nil, .nil⟩
  | app h1 h2 h3 i1 i2 i3 =>
    intro g c ρ' k
    obtain ⟨f, a, l⟩ := i1 g c.1 k; obtain ⟨w, b, m⟩ := i2 g c.2 k
    have gf := Good.ev h1 g c.1; have gw := Good.ev h2 g c.2
    generalize e : Val.fn _ _ = f0 at l
    cases l with
    | dead q => cases e; exact (q _ _ gw h3).elim
    | fn q => cases e; obtain ⟨r, c, n⟩ := i3 ⟨gw, gf.2⟩ gf.1 (.cons m q); exact ⟨r, .app a b c, n⟩
    | _ => cases e
  | cons _ _ i1 i2 =>
    intro g c ρ' k; obtain ⟨x, a, l⟩ := i1 g c.1 k; obtain ⟨y, b, m⟩ := i2 g c.2 k; exact ⟨_, .cons a b, .pair l m⟩
  | none _ _ i1 i2 =>
    intro g c ρ' k; obtain ⟨x, a, l⟩ := i1 g c.1 k; obtain ⟨y, b, m⟩ := i2 g c.2.1 k
    generalize e : Val.nil = g at l
    cases l with
    | nil => exact ⟨y, .none a b, m⟩
    | _ => cases e
  | some h1 _ i1 i2 =>
    intro g c ρ' k; obtain ⟨x, a, l⟩ := i1 g c.1 k
    have gp := Good.ev h1 g c.1
    generalize e : Val.pair _ _ = g at l
    cases l with
    | pair s t => cases e; obtain ⟨y, b, m⟩ := i2 ⟨gp.2, gp.1, ‹_›⟩ c.2.2 (.cons t (.cons s k)); exact ⟨y, .some a b, m⟩
    | _ => cases e
theorem Ld.data : ∀ {d : Data} {v}, Ld d.toVal v → v = d.toVal
  | .nil, _, h => by
    generalize e : Data.nil.toVal = g at h
    cases h with | nil => rfl | _ => cases e
  | .pair _ _, _, h => by
    generalize e : (Data.pair _ _).toVal = g at h
    cases h with | pair a b => cases e; rw [Ld.data a, Ld.data b] | _ => cases e
theorem small_opaque : small.Opaque := by
  intro a b a' b' f g hf hg nf ng
  have isf : ∀ {a b f : small.V}, small.App2 small.s a b f → ∃ c σ, f.1 = .fn c σ := by
    rintro a b f ⟨h, ⟨_, _, e, h1⟩, ⟨_, _, e1, h2⟩⟩
    cases e
    generalize hh : h.1 = y at h1 e1; subst e1; cases h1
    generalize hh : f.1 = y at h2; cases h2; exact ⟨_, _, rfl⟩
  obtain ⟨c, σ, ef⟩ := isf hf; obtain ⟨c', σ', eg⟩ := isf hg
  have one : ∀ {f g : small.V} {c σ}, f.1 = .fn c σ → (∀ x r, ¬ small.App f x r) → ∀ q d, small.App q f (small.dat d) → small.App q g (small.dat d) := by
    rintro f g c σ e n q d ⟨b, τ, eq, h⟩
    have dead : Dead c σ := fun w r gw h =>
      have h' : App f.1 w r := ⟨_, _, e, h⟩
      n ⟨w, good_made gw⟩ ⟨r, sm_made f.2 (good_made gw) h'⟩ h'
    have gq := made_good q.2; rw [eq] at gq
    obtain ⟨r, k, l⟩ := Ld.go h ⟨made_good f.2, gq.2⟩ gq.1 (.cons (e ▸ .dead dead) (LdE.refl _) : LdE _ (.cons g.1 τ))
    have e := l.data; subst e; exact ⟨_, _, eq, k⟩
  exact fun q d => ⟨one ef nf q d, one eg ng q d⟩

def rc : Data → Prog
  | .nil => .split (.var 0) .nil stuck
  | .pair x y => .split (.var 0) stuck (.split (.app (.lam (rc x)) (.var 1)) (.app (.lam (rc y)) (.var 0)) stuck)
theorem rc_closed : ∀ d k, closedAt (k+1) (rc d)
  | .nil, k => by simp [rc, closedAt, stuck]
  | .pair x y, k => by exact ⟨by simp [closedAt], by simp [closedAt, stuck], ⟨rc_closed x _, by simp [closedAt]⟩, ⟨rc_closed y _, by simp [closedAt]⟩, by simp [closedAt, stuck]⟩
theorem rc_yes : ∀ d σ, Ev (.cons d.toVal σ) (rc d) .nil
  | .nil, _ => .none (.var rfl) .nil
  | .pair x y, _ => .some (.var rfl) (.none (.app .lam (.var rfl) (rc_yes x _)) (.app .lam (.var rfl) (rc_yes y _)))
theorem rc_no : ∀ d {v σ r}, Ev (.cons v σ) (rc d) r → v = d.toVal
  | .nil, _, _, _, h => by
    cases h with
    | none a _ => cases a with | var e => exact Option.some.inj e
    | some _ b => exact (stuck_is b).elim
  | .pair x y, _, _, _, h => by
    cases h with
    | none _ b => exact (stuck_is b).elim
    | some a b =>
    cases a with | var e =>
    cases b with
    | some _ b => exact (stuck_is b).elim
    | none a b =>
    cases a with | app a1 a2 a3 => cases b with | app b1 b2 b3 =>
    cases a1; cases b1
    cases a2 with | var e1 => cases b2 with | var e2 =>
    cases e1; cases e2
    rw [Option.some.inj e, rc_no x a3, rc_no y b3]; rfl
theorem small_recognises : small.Recognises := fun d => by
  have m : Made (.fn (rc d) .nil) := ⟨.lam (rc d), rc_closed d 0, .lam⟩
  refine ⟨⟨_, m⟩, ⟨small.dat .nil, _, _, rfl, rc_yes d _⟩, fun d' ne r => ?_⟩
  rintro ⟨b, σ, e, h⟩; cases e; exact ne (sm_inj (rc_no d h))
end SmallI

#print axioms small_alike
#print axioms small_finite
#print axioms small_text
#print axioms small_opaque
#print axioms small_recognises

end Kamea.Features
