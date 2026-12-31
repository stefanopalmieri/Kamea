import Kamea.Features.Basic
import Kamea.Lisp.Values

/-!
# The ten forms have the features

An error is no value here, so likeness is that of the data programs give. Finitely many
beginnings is had from the interpreter that is there.
-/

namespace Kamea.Features

section LispI
set_option linter.unusedSectionVars false
open Kamea.Lisp Kamea.Lisp.Values Names
variable (A : Type) [DecidableEq A] [Truth A] [Names A]
variable {A}
theorem li_made {f w r : Val A} : Made f → Made w → App f w (.val r) → Made r := by
  rintro ⟨p, c, h⟩ ⟨q, e, k⟩ l; exact ⟨.app p q, ⟨c, e⟩, (app_val h k).2 l⟩
theorem li_dat (d : Data A) : Made d.toVal := ⟨.quote d, trivial, .quote⟩
omit [DecidableEq A] [Truth A] [Names A] in
theorem li_inj : ∀ {d d' : Data A}, d.toVal = d'.toVal → d = d'
  | .atom _, .atom _, h => by cases h; rfl
  | .atom _, .pair _ _, h => by cases h
  | .pair _ _, .atom _, h => by cases h
  | .pair _ _, .pair _ _, h => by injection h with h1 h2; rw [li_inj h1, li_inj h2]
theorem v0 {v : Val A} {ρ} : Ev (.cons v ρ) (.var 0) (.val v) := .var (n := 0)
theorem v1 {v w : Val A} {ρ} : Ev (.cons w (.cons v ρ)) (.var 1) (.val v) := .var (n := 1)
theorem v2 {v w x : Val A} {ρ} : Ev (.cons x (.cons w (.cons v ρ))) (.var 2) (.val v) := .var (n := 2)
def sB : Prog A := .app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))
variable (A) in
/-- The ten forms. An error is no value. -/
def lispL : Lang where
  V := {v : Val A // Made v}
  App f x r := App f.1 x.1 (.val r.1)
  one h k := Subtype.ext (Res.val.inj (h.one k))
  k := ⟨.fn (.lam (.var 1)) .nil, .lam (.lam (.var 1)), by simp [closedAt], .lam⟩
  s := ⟨.fn (.lam (.lam sB)) .nil, .lam (.lam (.lam sB)), by simp [sB, closedAt], .lam⟩
  k_is x := by
    have h : App (.fn (.lam (.var 1)) .nil) x.1 (.val (.fn (.var 1) (.cons x.1 .nil))) := app_fn.2 .lam
    refine ⟨⟨_, li_made ⟨.lam (.lam (.var 1)), by simp [closedAt], .lam⟩ x.2 h⟩, h, fun y r => ⟨fun h => ?_, ?_⟩⟩
    · exact Subtype.ext (Res.val.inj (Ev.one (app_fn.1 h) v1))
    · rintro rfl; exact app_fn.2 v1
  s_is f := by
    have ms : Made (A := A) (.fn (.lam (.lam sB)) .nil) := ⟨.lam (.lam (.lam sB)), by simp [sB, closedAt], .lam⟩
    have h : App _ f.1 (.val (.fn (.lam sB) (.cons f.1 .nil))) := app_fn.2 .lam
    refine ⟨⟨_, li_made ms f.2 h⟩, h, fun g => ?_⟩
    have h' : App _ g.1 (.val (.fn sB (.cons g.1 (.cons f.1 .nil)))) := app_fn.2 .lam
    refine ⟨⟨_, li_made (li_made ms f.2 h) g.2 h'⟩, h', fun x r => app_fn.trans ⟨?_, ?_⟩⟩
    · intro h
      cases h with | app h1 h2 h3 =>
      have q1 := (app_val v2 v0).1 h1; have q2 := (app_val v1 v0).1 h2
      exact ⟨⟨_, li_made f.2 x.2 q1⟩, ⟨_, li_made g.2 x.2 q2⟩, q1, q2, app_fn.2 h3⟩
    · rintro ⟨a, b, h1, h2, h3⟩
      exact (app_val ((app_val v2 v0).2 h1) ((app_val v1 v0).2 h2)).2 h3
  D := Data A
  dat d := ⟨d.toVal, li_dat d⟩
  dat_inj h := li_inj (congrArg Subtype.val h)
  nil := .atom Truth.ff
  pair := .pair
  nil_ne := by simp
  join := by
    have m : Made (A := A) (.fn (.lam (.bin .cons (.var 1) (.var 0))) .nil) := ⟨.lam (.lam (.bin .cons (.var 1) (.var 0))), by simp [closedAt], .lam⟩
    refine ⟨⟨_, m⟩, fun x y => ?_⟩
    have h : App (.fn (.lam (.bin .cons (.var 1) (.var 0))) .nil) x.toVal (.val (.fn (.bin .cons (.var 1) (.var 0)) (.cons x.toVal .nil))) := app_fn.2 .lam
    exact ⟨⟨_, li_made m (li_dat x) h⟩, h, app_fn.2 (.bin (o := .cons) v1 v0)⟩
  split a g := by
    obtain ⟨pa, ca, ha⟩ := a.2; obtain ⟨pg, cg, hg⟩ := g.2
    let b : Prog A := .ite (.un .pairp (.var 0)) (.app (.app (.var 1) (.un .car (.var 0))) (.un .cdr (.var 0))) (.var 2)
    refine ⟨⟨.fn b (.cons g.1 (.cons a.1 .nil)), .app (.app (.lam (.lam (.lam b))) pa) pg, by simp [b, closedAt, ca, cg],
      .app (.app .lam ha .lam) hg .lam⟩, app_fn.2 (.ite_no (.un (o := .pairp) v0) v2), fun x y r => ?_⟩
    rintro ⟨h, k, k'⟩
    exact app_fn.2 (.ite_yes (.un (o := .pairp) v0) ((app_val ((app_val v1 (.un (o := .car) v0)).2 k) (.un (o := .cdr) v0)).2 k'))
/-- What no program can tell apart, errors seen from outside included, is alike here. -/
theorem lisp_alike {v w : (lispL A).V} (a : Values.Alike v.1 w.1) : (lispL A).Alike v w := by
  have one : ∀ {v w : (lispL A).V}, Values.Alike v.1 w.1 → ∀ q d, (lispL A).App q v ((lispL A).dat d) → (lispL A).App q w ((lispL A).dat d) := by
    intro v w a q d h
    obtain ⟨r, k, z⟩ := app_alike q.2 q.2 v.2 w.2 (.refl _) a h
    cases z with | val z =>
    have e := (z.1 (.var 0) (.val d) Nat.zero_lt_one).1 v0
    cases Ev.one e v0; exact k
  exact fun q d => ⟨one a q d, one a.symm q d⟩
theorem lisp_finite : (lispL A).Finite := by
  refine ⟨[⟨readerV, reader_made⟩], fun v => ?_⟩
  obtain ⟨p, c, h⟩ := v.2
  obtain ⟨r, k, a⟩ := read_text ⟨p, _, rfl, c, h, .refl _⟩
  have k' : (lispL A).App ⟨readerV, reader_made⟩ ((lispL A).dat (rep p)) ⟨r, li_made reader_made (li_dat _) k⟩ := k
  exact ⟨_, .call (.prim (by simp)) (.dat (rep p)) k', lisp_alike a⟩
/-- Its programs, written as they are written there, are a most general way. -/
def LText (t : Data A) (v : (lispL A).V) : Prop := ∃ (p : Prog A) (w : (lispL A).V), t = rep p ∧ closedAt 0 p ∧ Ev .nil p (.val w.1) ∧ (lispL A).Alike v w
theorem lisp_text : (lispL A).MostGeneral LText := by
  have like : ∀ {t} {v w : (lispL A).V}, LText t v → (lispL A).Alike v w → LText t w :=
    fun ⟨p, x, a, b, c, d⟩ h => ⟨p, x, a, b, c, h.symm.trans d⟩
  refine (Lang.general_iff (L := lispL A) (W := LText) like).2 ⟨⟨⟨_, reader_made⟩, ?_⟩, fun v => ?_, ?_, ?_⟩
  · rintro t v ⟨p, w, rfl, c, h, a⟩
    obtain ⟨r, k, a'⟩ := read_text ⟨p, _, rfl, c, h, .refl _⟩
    exact ⟨⟨r, li_made reader_made (li_dat _) k⟩, k, a.trans (lisp_alike a')⟩
  · obtain ⟨p, c, h⟩ := v.2; exact ⟨_, p, v, rfl, c, h, .refl _⟩
  · obtain ⟨g, m, h⟩ := data_written (A := A)
    exact ⟨⟨g, m⟩, fun d => ⟨rep (.quote d), (h d).1, .quote d, (lispL A).dat d, rfl, trivial, .quote, .refl _⟩⟩
  · let b : Prog A := .bin .cons (.quote (nm .app)) (.bin .cons (.var 1) (.var 0))
    have m : Made (.fn (.lam b) .nil) := ⟨.lam (.lam b), by simp [b, closedAt], .lam⟩
    refine ⟨⟨_, m⟩, ?_⟩
    rintro _ _ f w r ⟨p, f', rfl, c, h, a⟩ ⟨q, w', rfl, c', h', a'⟩ h3
    obtain ⟨r', h4, z⟩ := Lang.app_alike a a' h3
    have h0 : App (.fn (.lam b) .nil) (rep p).toVal (.val (.fn b (.cons (rep p).toVal .nil))) := app_fn.2 .lam
    exact ⟨rep (.app p q), ⟨⟨_, li_made m (li_dat _) h0⟩, h0, app_fn.2 (.bin (o := .cons) .quote (.bin (o := .cons) v1 v0))⟩,
      .app p q, r', rfl, ⟨c, c'⟩, (app_val h h').2 h4, z⟩

def elen : Env A → Nat | .nil => 0 | .cons _ ρ => elen ρ + 1
mutual
def GoodL : Val A → Prop | .atom _ => True | .pair x y => GoodL x ∧ GoodL y | .fn b ρ => closedAt (elen ρ+1) b ∧ GoodLE ρ
def GoodLE : Env A → Prop | .nil => True | .cons v ρ => GoodL v ∧ GoodLE ρ
end
omit [DecidableEq A] [Truth A] [Names A] in
theorem GoodLE.get : ∀ {ρ : Env A} {i v}, GoodLE ρ → ρ.get i = .val v → GoodL v
  | .nil, _, _, _, e => by cases e
  | .cons _ _, 0, _, h, e => by cases e; exact h.1
  | .cons _ _, _+1, _, h, e => GoodLE.get h.2 e
omit [DecidableEq A] [Truth A] [Names A] in
theorem goodL_dat : ∀ d : Data A, GoodL d.toVal | .atom _ => trivial | .pair x y => ⟨goodL_dat x, goodL_dat y⟩
theorem GoodL.ev {ρ : Env A} {p r} (h : Ev ρ p r) : GoodLE ρ → closedAt (elen ρ) p → ∀ {v}, r = .val v → GoodL v := by
  induction h with
  | quote => intro _ _ v e; cases e; exact goodL_dat _
  | var => exact fun g _ _ e => g.get e
  | lam => intro g c v e; cases e; exact ⟨c, g⟩
  | app _ _ _ i1 i2 i3 => exact fun g c _ e => i3 ⟨i2 g c.2 rfl, (i1 g c.1 rfl).2⟩ (i1 g c.1 rfl).1 e
  | ite_no _ _ _ i2 => exact fun g c _ e => i2 g c.2.2 e
  | ite_yes _ _ _ i2 => exact fun g c _ e => i2 g c.2.1 e
  | @un ρ o a w _ i =>
    intro g c v e; have h := i g c rfl
    cases o <;> cases w <;> cases e <;> first | exact h.1 | exact h.2 | trivial
  | @bin ρ o a b w x _ _ i1 i2 =>
    intro g c v e; have h1 := i1 g c.1 rfl; have h2 := i2 g c.2 rfl
    cases o with
    | cons => cases e; exact ⟨h1, h2⟩
    | eq => cases w with
      | atom => cases x <;> cases e; trivial
      | _ => cases e
  | _ => intro _ _ v e; cases e
theorem made_goodL {v : Val A} : Made v → GoodL v := fun ⟨_, c, h⟩ => GoodL.ev h trivial c rfl
mutual
theorem goodL_made : ∀ {v : Val A}, GoodL v → Made v
  | .atom a, _ => li_dat (.atom a)
  | .pair _ _, h => by
    obtain ⟨p, c, e⟩ := goodL_made h.1; obtain ⟨q, d, k⟩ := goodL_made h.2
    exact ⟨.bin .cons p q, ⟨c, d⟩, .bin (o := .cons) e k⟩
  | .fn _ _, h => goodLE_made h.2 h.1
theorem goodLE_made : ∀ {ρ : Env A} {b}, GoodLE ρ → closedAt (elen ρ+1) b → Made (.fn b ρ)
  | .nil, b, _, c => ⟨.lam b, c, .lam⟩
  | .cons _ _, b, h, c => li_made (goodLE_made (b := .lam b) h.2 c) (goodL_made h.1) (app_fn.2 .lam)
end
def DeadL (b : Prog A) (ρ : Env A) : Prop := ∀ w r, GoodL w → ¬ Ev (.cons w ρ) b (.val r)
mutual
inductive LdL : Val A → Val A → Prop
  | dead {b ρ v} : DeadL b ρ → (∀ x y, v ≠ .pair x y) → LdL (.fn b ρ) v
  | atom {a} : LdL (.atom a) (.atom a)
  | pair {x y x' y'} : LdL x x' → LdL y y' → LdL (.pair x y) (.pair x' y')
  | fn {b ρ ρ'} : LdLE ρ ρ' → LdL (.fn b ρ) (.fn b ρ')
inductive LdLE : Env A → Env A → Prop
  | nil : LdLE .nil .nil
  | cons {v w ρ ρ'} : LdL v w → LdLE ρ ρ' → LdLE (.cons v ρ) (.cons w ρ')
end
mutual
theorem LdL.refl : ∀ v : Val A, LdL v v
  | .atom _ => .atom | .pair x y => .pair (LdL.refl x) (LdL.refl y) | .fn _ ρ => .fn (LdLE.refl ρ)
theorem LdLE.refl : ∀ ρ : Env A, LdLE ρ ρ
  | .nil => .nil | .cons v ρ => .cons (LdL.refl v) (LdLE.refl ρ)
end
theorem LdLE.get : ∀ {ρ ρ' : Env A}, LdLE ρ ρ' → ∀ i {v}, ρ.get i = .val v → ∃ v', ρ'.get i = .val v' ∧ LdL v v'
  | _, _, .nil, _, _, e => by cases e
  | _, _, .cons a _, 0, _, e => by cases e; exact ⟨_, rfl, a⟩
  | _, _, .cons _ b, i+1, _, e => LdLE.get b i e
theorem LdL.un {v w x : Val A} (l : LdL v w) (o : Un) (h : o.on v = .val x) : ∃ y, o.on w = .val y ∧ LdL x y := by
  cases l with
  | dead _ n =>
    cases o <;> cases h
    cases w with | pair => exact absurd rfl (n _ _) | _ => exact ⟨_, rfl, .refl _⟩
  | atom => exact ⟨x, h, .refl x⟩
  | pair a b => cases o <;> cases h <;> first | exact ⟨_, rfl, a⟩ | exact ⟨_, rfl, b⟩ | exact ⟨_, rfl, .refl _⟩
  | fn a => cases o <;> cases h; exact ⟨_, rfl, .refl _⟩
theorem LdL.bin {v w v' w' x : Val A} (l : LdL v w) (l' : LdL v' w') (o : Bin) (h : o.on v v' = .val x) :
    ∃ y, o.on w w' = .val y ∧ LdL x y := by
  cases o with
  | cons => cases h; exact ⟨_, rfl, .pair l l'⟩
  | eq =>
    cases v with
    | atom => cases v' with
      | atom => cases l; cases l'; exact ⟨x, h, .refl x⟩
      | _ => cases h
    | _ => cases h
theorem LdL.go {ρ : Env A} {p r} (h : Ev ρ p r) : GoodLE ρ → closedAt (elen ρ) p → ∀ {v}, r = .val v →
    ∀ {ρ'}, LdLE ρ ρ' → ∃ v', Ev ρ' p (.val v') ∧ LdL v v' := by
  induction h with
  | quote => intro _ _ v e ρ' k; cases e; exact ⟨_, .quote, .refl _⟩
  | @var ρ n => intro _ _ v e ρ' k; obtain ⟨v', a, l⟩ := k.get n e; exact ⟨v', a ▸ .var, l⟩
  | lam => intro _ _ v e ρ' k; cases e; exact ⟨_, .lam, .fn k⟩
  | app h1 h2 h3 i1 i2 i3 =>
    intro g c v e ρ' k
    have gf := GoodL.ev h1 g c.1 rfl; have gw := GoodL.ev h2 g c.2 rfl
    obtain ⟨f, a, l⟩ := i1 g c.1 rfl k; obtain ⟨w, b, m⟩ := i2 g c.2 rfl k
    cases l with
    | dead q => exact (q _ _ gw (e ▸ h3)).elim
    | fn q => obtain ⟨r, c, n⟩ := i3 ⟨gw, gf.2⟩ gf.1 e (.cons m q); exact ⟨r, .app a b c, n⟩
  | ite_no _ _ i1 i2 =>
    intro g c v e ρ' k; obtain ⟨_, a, l⟩ := i1 g c.1 rfl k; cases l; obtain ⟨r, b, m⟩ := i2 g c.2.2 e k; exact ⟨r, .ite_no a b, m⟩
  | ite_yes _ _ i1 i2 =>
    intro g c v e ρ' k; obtain ⟨_, a, l⟩ := i1 g c.1 rfl k; cases l; obtain ⟨r, b, m⟩ := i2 g c.2.1 e k; exact ⟨r, .ite_yes a b, m⟩
  | un _ i =>
    intro g c v e ρ' k; obtain ⟨_, a, l⟩ := i g c rfl k; obtain ⟨y, q, m⟩ := l.un _ e; exact ⟨y, q ▸ .un a, m⟩
  | bin _ _ i1 i2 =>
    intro g c v e ρ' k; obtain ⟨_, a, l⟩ := i1 g c.1 rfl k; obtain ⟨_, b, l'⟩ := i2 g c.2 rfl k
    obtain ⟨y, q, m⟩ := l.bin l' _ e; exact ⟨y, q ▸ .bin a b, m⟩
  | _ => intro _ _ v e; cases e
omit [DecidableEq A] [Truth A] [Names A] in
theorem LdL.data [DecidableEq A] [Truth A] : ∀ {d : Data A} {v}, LdL d.toVal v → v = d.toVal
  | .atom _, _, h => by
    generalize e : (Data.atom _).toVal = g at h
    cases h <;> cases e; rfl
  | .pair _ _, _, h => by
    generalize e : (Data.pair _ _).toVal = g at h
    cases h with | pair a b => cases e; rw [LdL.data a, LdL.data b] | _ => cases e
theorem lisp_opaque : (lispL A).Opaque := by
  intro a b a' b' f g hf hg nf ng
  have isf : ∀ {a b f : (lispL A).V}, (lispL A).App2 (lispL A).s a b f → ∃ c σ, f.1 = .fn c σ := by
    rintro a b f ⟨h, h1, h2⟩
    have e : h.1 = _ := Res.val.inj (Ev.one (app_fn.1 h1) .lam)
    have h2 : App h.1 b.1 (.val f.1) := h2
    rw [e] at h2
    exact ⟨_, _, Res.val.inj (Ev.one (app_fn.1 h2) .lam)⟩
  obtain ⟨c, σ, ef⟩ := isf hf; obtain ⟨c', σ', eg⟩ := isf hg
  have one : ∀ {f g : (lispL A).V} {c σ c' σ'}, f.1 = .fn c σ → g.1 = .fn c' σ' → (∀ x r, ¬ (lispL A).App f x r) →
      ∀ q d, (lispL A).App q f ((lispL A).dat d) → (lispL A).App q g ((lispL A).dat d) := by
    rintro f g c σ c' σ' e e' n q d h
    have dead : DeadL c σ := fun w r gw h =>
      have h' : App f.1 w (.val r) := e ▸ app_fn.2 h
      n ⟨w, goodL_made gw⟩ ⟨r, li_made f.2 (goodL_made gw) h'⟩ h'
    obtain ⟨r, k, l⟩ := LdL.go (ρ' := .cons g.1 (.cons q.1 .nil)) h ⟨made_goodL f.2, made_goodL q.2, trivial⟩
      (by simp [closedAt, elen]) rfl (.cons (e ▸ .dead dead (by simp [e'])) (LdLE.refl _))
    have e := l.data; subst e; exact k
  exact fun q d => ⟨one ef eg nf q d, one eg ef ng q d⟩
def badP : Prog A := .app falseP falseP
def recP : Prog A := .ite (.app (.var 1) (.var 0)) falseP badP
theorem lisp_recognises : (lispL A).Recognises := fun d => by
  let F : Val A := .fn equalBody (.cons d.toVal (.cons Kamea.Lisp.selfV .nil))
  have mF : Ev .nil (.app equal (.quote d)) (.val F) := .app (.app .lam .lam .lam) .quote .lam
  have m : Made (.fn recP (.cons F .nil)) := ⟨.app (.lam (.lam recP)) (.app equal (.quote d)),
    by simp [recP, badP, closedAt, equal, equalSelf, equalBody, falseP], .app .lam mF .lam⟩
  have ask : ∀ d' : Data A, Ev (.cons d'.toVal (.cons F .nil)) (.app (.var 1) (.var 0)) (.val (truth (d.same d'))) :=
    fun d' => .app v1 v0 (equalBody_ev d d')
  have wrong : ∀ {ρ : Env A} {r}, ¬ Ev ρ badP (.val r) := fun h => by
    unfold badP falseP at h
    cases h with | app a _ _ => cases Ev.one a .quote
  refine ⟨⟨_, m⟩, ⟨(lispL A).dat (.atom Truth.ff), app_fn.2 (.ite_yes ?_ .quote)⟩, fun d' ne r h => ?_⟩
  · have := ask d; rwa [(Data.same_iff d d).2 rfl] at this
  · have := ask d'
    rw [show d.same d' = false by rw [← Bool.not_eq_true, Data.same_iff]; exact fun e => ne e.symm] at this
    have h := app_fn.1 h
    unfold recP at h
    cases h with
    | ite_no _ k => exact wrong k
    | ite_yes k _ => exact Truth.ne (Val.atom.inj (Res.val.inj (Ev.one k this)))
end LispI

section
open Kamea.Lisp
/-- The ten forms have all three. -/
theorem lisp_has (A : Type) [DecidableEq A] [Truth A] [Names A] :
    (lispL A).Finite ∧ (lispL A).Opaque ∧ (lispL A).Recognises := ⟨lisp_finite, lisp_opaque, lisp_recognises⟩
end

#print axioms lisp_text
#print axioms lisp_has

end Kamea.Features
