import Kamea.Lisp.Tower

/-! # Equals for equals
In the Lisp, what behaves the same can be exchanged, and no program finds out.

* `equals_for_equals`: two programs with the same results whatever the variables can be
  exchanged anywhere inside any program, and its function-free answers stay the same.
* `functions_alike`: two functions that give the same on every argument, however they are
  written, are the same to every program that is given one of them.

`Kamea/Trees.lean` has the contrast: in tree calculus only identical programs can be exchanged. -/
set_option linter.unusedSectionVars false
namespace Kamea.Lisp
variable {A : Type} [DecidableEq A] [Truth A]

/-- The same results, whatever the variables. -/
def Same (p q : Prog A) : Prop := ∀ (ρ : Env A) r, Ev ρ p r ↔ Ev ρ q r
/-- The same results on every argument. -/
def SameFn (b : Prog A) (ρ : Env A) (b' : Prog A) (ρ' : Env A) : Prop :=
  ∀ w r, Ev (.cons w ρ) b r ↔ Ev (.cons w ρ') b' r

/-- `q` is `p` with some parts exchanged for the same. -/
inductive Exch : Prog A → Prog A → Prop
  | quote {d} : Exch (.quote d) (.quote d)
  | var {n} : Exch (.var n) (.var n)
  | lam {b b'} : Exch b b' → Exch (.lam b) (.lam b')
  | app {f f' x x'} : Exch f f' → Exch x x' → Exch (.app f x) (.app f' x')
  | ite {c c' t t' e e'} : Exch c c' → Exch t t' → Exch e e' → Exch (.ite c t e) (.ite c' t' e')
  | un {o a a'} : Exch a a' → Exch (.un o a) (.un o a')
  | bin {o a a' b b'} : Exch a a' → Exch b b' → Exch (.bin o a b) (.bin o a' b')
  | same {p m q} : Exch p m → Same m q → Exch p q
theorem Exch.refl : ∀ p : Prog A, Exch p p
  | .quote _ => .quote | .var _ => .var | .lam b => .lam (refl b) | .app f x => .app (refl f) (refl x)
  | .ite c t e => .ite (refl c) (refl t) (refl e) | .un _ a => .un (refl a) | .bin _ a b => .bin (refl a) (refl b)
mutual
inductive VX : Val A → Val A → Prop
  | atom {a} : VX (.atom a) (.atom a)
  | pair {x y x' y'} : VX x x' → VX y y' → VX (.pair x y) (.pair x' y')
  | fn {b b' ρ ρ'} : Exch b b' → EX ρ ρ' → VX (.fn b ρ) (.fn b' ρ')
  | same {v b ρ b' ρ'} : VX v (.fn b ρ) → SameFn b ρ b' ρ' → VX v (.fn b' ρ')
inductive EX : Env A → Env A → Prop
  | nil : EX .nil .nil
  | cons {v v' ρ ρ'} : VX v v' → EX ρ ρ' → EX (.cons v ρ) (.cons v' ρ')
end
inductive RX : Res A → Res A → Prop
  | val {v v'} : VX v v' → RX (.val v) (.val v')
  | unbound : RX (.err .unbound) (.err .unbound)
  | notFn {v v'} : VX v v' → RX (.err (.notFn v)) (.err (.notFn v'))
  | notPair {v v'} : VX v v' → RX (.err (.notPair v)) (.err (.notPair v'))
  | notAtom {v v'} : VX v v' → RX (.err (.notAtom v)) (.err (.notAtom v'))
  | notTruth {v v'} : VX v v' → RX (.err (.notTruth v)) (.err (.notTruth v'))
theorem VX.data : ∀ d : Data A, VX d.toVal d.toVal
  | .atom _ => .atom | .pair x y => .pair (data x) (data y)
theorem VX.fn_l {v : Val A} {b : Prog A} {ρ : Env A} (h : VX v (.fn b ρ)) : ∃ b' ρ', v = .fn b' ρ' := by
  generalize e : Val.fn b ρ = u at h
  induction h using VX.rec (motive_2 := fun _ _ _ => True) generalizing b ρ with
  | fn => exact ⟨_, _, rfl⟩ | same _ _ i => exact i rfl | nil => trivial | cons => trivial | _ => cases e
theorem VX.data_eq : ∀ {d : Data A} {v}, VX d.toVal v → v = d.toVal
  | .atom a, v, h => by
    change VX (.atom a) v at h
    cases h with
    | atom => rfl
    | same q _ => obtain ⟨_, _, e⟩ := q.fn_l; cases e
  | .pair x y, v, h => by
    change VX (.pair x.toVal y.toVal) v at h
    cases h with
    | pair a b => rw [data_eq a, data_eq b]; rfl
    | same q _ => obtain ⟨_, _, e⟩ := q.fn_l; cases e
theorem EX.get {ρ ρ' : Env A} (h : EX ρ ρ') : ∀ i, RX (ρ.get i) (ρ'.get i) := by
  induction h using EX.rec (motive_1 := fun _ _ _ => True) with
  | nil => intro i; cases i <;> exact .unbound
  | cons h _ _ ih => intro i; cases i with | zero => exact .val h | succ i => exact ih i
  | _ => trivial
theorem VX.atom_r {a : A} {v : Val A} (h : VX v (.atom a)) : v = .atom a := by cases h; rfl
theorem VX.un {v v' : Val A} (h : VX v v') : ∀ o : Un, RX (o.on v) (o.on v') := by
  intro o
  cases h with
  | atom => cases o <;> first | exact .notPair .atom | exact .val .atom
  | pair a b => cases o <;> first | exact .val a | exact .val b | exact .val .atom
  | fn a b => cases o <;> first | exact .notPair (.fn a b) | exact .val .atom
  | same a b =>
    obtain ⟨_, _, rfl⟩ := a.fn_l
    cases o <;> first | exact .notPair (.same a b) | exact .val .atom
theorem VX.bin {v v' w w' : Val A} (h : VX v v') (k : VX w w') : ∀ o : Bin, RX (o.on v w) (o.on v' w') := by
  have k0 : ∀ {a : A} {w w'}, VX w w' → RX (Bin.on .eq (.atom a) w) (Bin.on .eq (.atom a) w') := by
    intro a w w' k
    cases k with
    | atom => exact .val .atom
    | pair a b => exact .notAtom (.pair a b)
    | fn a b => exact .notAtom (.fn a b)
    | same a b => obtain ⟨_, _, rfl⟩ := a.fn_l; exact .notAtom (.same a b)
  have h0 : ∀ {v v' : Val A}, VX v v' → (∀ a, v ≠ .atom a) → RX (Bin.on .eq v w) (Bin.on .eq v' w') := by
    intro v v' h n
    cases h with
    | atom => exact absurd rfl (n _)
    | pair a b => exact .notAtom (.pair a b)
    | fn a b => exact .notAtom (.fn a b)
    | same a b => obtain ⟨_, _, rfl⟩ := a.fn_l; exact .notAtom (.same a b)
  intro o
  cases o with
  | cons => exact .val (.pair h k)
  | eq =>
    cases v with
    | atom a => cases VX.data_eq (d := .atom a) h; exact k0 k
    | _ => exact h0 h (by simp)

/-- The last piece of `Exch`, with any exchange of the whole set aside. -/
inductive Top : Prog A → Prog A → Prop
  | quote {d} : Top (.quote d) (.quote d)
  | var {n} : Top (.var n) (.var n)
  | lam {b b'} : Exch b b' → Top (.lam b) (.lam b')
  | app {f f' x x'} : Exch f f' → Exch x x' → Top (.app f x) (.app f' x')
  | ite {c c' t t' e e'} : Exch c c' → Exch t t' → Exch e e' → Top (.ite c t e) (.ite c' t' e')
  | un {o a a'} : Exch a a' → Top (.un o a) (.un o a')
  | bin {o a a' b b'} : Exch a a' → Exch b b' → Top (.bin o a b) (.bin o a' b')
theorem Exch.top {p q : Prog A} (h : Exch p q) : ∃ m, Top p m ∧ ∀ ρ r, Ev ρ m r → Ev ρ q r := by
  induction h with
  | quote => exact ⟨_, .quote, fun _ _ => id⟩
  | var => exact ⟨_, .var, fun _ _ => id⟩
  | lam a => exact ⟨_, .lam a, fun _ _ => id⟩
  | app a b => exact ⟨_, .app a b, fun _ _ => id⟩
  | ite a b c => exact ⟨_, .ite a b c, fun _ _ => id⟩
  | un a => exact ⟨_, .un a, fun _ _ => id⟩
  | bin a b => exact ⟨_, .bin a b, fun _ _ => id⟩
  | same _ s i => obtain ⟨m, t, k⟩ := i; exact ⟨m, t, fun ρ r h => (s ρ r).1 (k ρ r h)⟩

/-- **Exchange parts of a program, or of what it is given, for the same, and its result is
the same**, but for exchanges of that kind in it. -/
theorem exchanged {ρ : Env A} {p : Prog A} {r : Res A} (h : Ev ρ p r) :
    ∀ {p' ρ'}, Exch p p' → EX ρ ρ' → ∃ r', Ev ρ' p' r' ∧ RX r r' := by
  -- it is enough to treat the last piece
  suffices H : ∀ {p' ρ'}, Top p p' → EX ρ ρ' → ∃ r', Ev ρ' p' r' ∧ RX r r' by
    intro p' ρ' a b
    obtain ⟨m, t, k⟩ := a.top
    obtain ⟨r', q, s⟩ := H t b
    exact ⟨r', k _ _ q, s⟩
  have go : ∀ {ρ : Env A} {p : Prog A} {r : Res A}, (∀ {p' ρ'}, Top p p' → EX ρ ρ' → ∃ r', Ev ρ' p' r' ∧ RX r r') →
      ∀ {p' ρ'}, Exch p p' → EX ρ ρ' → ∃ r', Ev ρ' p' r' ∧ RX r r' := by
    intro ρ p r H p' ρ' a b
    obtain ⟨m, t, k⟩ := a.top
    obtain ⟨r', q, s⟩ := H t b
    exact ⟨r', k _ _ q, s⟩
  have bad : ∀ {e : Err A} {r'}, RX (.err e) r' → ∃ e', r' = .err e' := by
    intro e r' h; cases h <;> exact ⟨_, rfl⟩
  induction h with
  | quote => intro p' ρ' t _; cases t; exact ⟨_, .quote, .val (.data _)⟩
  | var => intro p' ρ' t hρ; cases t; exact ⟨_, .var, hρ.get _⟩
  | lam => intro p' ρ' t hρ; cases t with | lam a => exact ⟨_, .lam, .val (.fn a hρ)⟩
  | @app _ _ _ bb σ _ r _ _ _ i1 i2 i3 =>
    intro p' ρ' t hρ
    cases t with | app a b =>
    obtain ⟨_, q1, s1⟩ := go i1 a hρ
    obtain ⟨_, q2, s2⟩ := go i2 b hρ
    cases s1 with | val s1 =>
    cases s2 with | @val _ w' s2 =>
    have key : ∀ {v v'}, VX v v' → v = .fn bb σ → ∃ b' σ', v' = .fn b' σ' ∧ ∃ r', Ev (.cons w' σ') b' r' ∧ RX r r' := by
      intro v v' h
      induction h using VX.rec (motive_2 := fun _ _ _ => True) with
      | fn a c _ => intro e; cases e; exact ⟨_, _, rfl, go i3 a (.cons s2 c)⟩
      | same _ s i =>
        intro e; obtain ⟨_, _, e', r', q, z⟩ := i e
        cases e'; exact ⟨_, _, rfl, r', (s _ _).1 q, z⟩
      | nil => trivial
      | cons => trivial
      | _ => intro e; cases e
    obtain ⟨_, _, rfl, r', q3, s3⟩ := key s1 rfl
    exact ⟨r', .app q1 q2 q3, s3⟩
  | app_e1 _ i =>
    intro p' ρ' t hρ; cases t with | app a b =>
    obtain ⟨_, q, s⟩ := go i a hρ; obtain ⟨_, rfl⟩ := bad s; exact ⟨_, .app_e1 q, s⟩
  | app_e2 _ _ i1 i2 =>
    intro p' ρ' t hρ; cases t with | app a b =>
    obtain ⟨_, q1, s1⟩ := go i1 a hρ; cases s1
    obtain ⟨_, q, s⟩ := go i2 b hρ; obtain ⟨_, rfl⟩ := bad s; exact ⟨_, .app_e2 q1 q, s⟩
  | app_no _ _ n i1 i2 =>
    intro p' ρ' t hρ; cases t with | app a b =>
    obtain ⟨_, q1, s1⟩ := go i1 a hρ
    obtain ⟨_, q2, s2⟩ := go i2 b hρ
    cases s1 with | val s1 => cases s2 with | val s2 =>
    refine ⟨_, .app_no q1 q2 ?_, .notFn s1⟩
    rintro b' σ' rfl
    obtain ⟨_, _, e⟩ := s1.fn_l; exact n _ _ e
  | ite_e _ i =>
    intro p' ρ' t hρ; cases t with | ite a b c =>
    obtain ⟨_, q, s⟩ := go i a hρ; obtain ⟨_, rfl⟩ := bad s; exact ⟨_, .ite_e q, s⟩
  | ite_no _ _ i1 i2 =>
    intro p' ρ' t hρ; cases t with | ite a b c =>
    obtain ⟨_, q, s⟩ := go i1 a hρ
    cases s with | val s => cases VX.data_eq (d := .atom _) s
                            obtain ⟨r', q', s'⟩ := go i2 c hρ; exact ⟨r', .ite_no q q', s'⟩
  | ite_yes _ _ i1 i2 =>
    intro p' ρ' t hρ; cases t with | ite a b c =>
    obtain ⟨_, q, s⟩ := go i1 a hρ
    cases s with | val s => cases VX.data_eq (d := .atom _) s
                            obtain ⟨r', q', s'⟩ := go i2 b hρ; exact ⟨r', .ite_yes q q', s'⟩
  | ite_bad _ n n' i =>
    intro p' ρ' t hρ; cases t with | ite a b c =>
    obtain ⟨_, q, s⟩ := go i a hρ
    cases s with | val s =>
    exact ⟨_, .ite_bad q (fun e => n (VX.atom_r (e ▸ s))) (fun e => n' (VX.atom_r (e ▸ s))), .notTruth s⟩
  | un _ i =>
    intro p' ρ' t hρ; cases t with | un a =>
    obtain ⟨_, q, s⟩ := go i a hρ; cases s with | val s => exact ⟨_, .un q, s.un _⟩
  | un_e _ i =>
    intro p' ρ' t hρ; cases t with | un a =>
    obtain ⟨_, q, s⟩ := go i a hρ; obtain ⟨_, rfl⟩ := bad s; exact ⟨_, .un_e q, s⟩
  | bin _ _ i1 i2 =>
    intro p' ρ' t hρ; cases t with | bin a b =>
    obtain ⟨_, q1, s1⟩ := go i1 a hρ
    obtain ⟨_, q2, s2⟩ := go i2 b hρ
    cases s1 with | val s1 => cases s2 with | val s2 => exact ⟨_, .bin q1 q2, s1.bin s2 _⟩
  | bin_e1 _ i =>
    intro p' ρ' t hρ; cases t with | bin a b =>
    obtain ⟨_, q, s⟩ := go i a hρ; obtain ⟨_, rfl⟩ := bad s; exact ⟨_, .bin_e1 q, s⟩
  | bin_e2 _ _ i1 i2 =>
    intro p' ρ' t hρ; cases t with | bin a b =>
    obtain ⟨_, q1, s1⟩ := go i1 a hρ; cases s1
    obtain ⟨_, q, s⟩ := go i2 b hρ; obtain ⟨_, rfl⟩ := bad s; exact ⟨_, .bin_e2 q1 q, s⟩

mutual
theorem VX.self : ∀ v : Val A, VX v v
  | .atom _ => .atom | .pair x y => .pair (VX.self x) (VX.self y) | .fn b ρ => .fn (.refl b) (EX.self ρ)
theorem EX.self : ∀ ρ : Env A, EX ρ ρ
  | .nil => .nil | .cons v ρ => .cons (VX.self v) (EX.self ρ)
end

/-! ## The two statements -/
/-- A program with a hole. -/
inductive Ctx (A : Type)
  | hole | lam (c : Ctx A) | appL (c : Ctx A) (x : Prog A) | appR (f : Prog A) (c : Ctx A)
  | iteC (c : Ctx A) (t e : Prog A) | iteT (c : Prog A) (t : Ctx A) (e : Prog A) | iteE (c t : Prog A) (e : Ctx A)
  | un (o : Un) (c : Ctx A) | binL (o : Bin) (c : Ctx A) (b : Prog A) | binR (o : Bin) (a : Prog A) (c : Ctx A)
def Ctx.fill {A : Type} : Ctx A → Prog A → Prog A
  | .hole, p => p | .lam c, p => .lam (c.fill p) | .appL c x, p => .app (c.fill p) x | .appR f c, p => .app f (c.fill p)
  | .iteC c t e, p => .ite (c.fill p) t e | .iteT c t e, p => .ite c (t.fill p) e | .iteE c t e, p => .ite c t (e.fill p)
  | .un o c, p => .un o (c.fill p) | .binL o c b, p => .bin o (c.fill p) b | .binR o a c, p => .bin o a (c.fill p)
theorem Ctx.exch {p q : Prog A} (h : Same p q) : ∀ C : Ctx A, Exch (C.fill p) (C.fill q)
  | .hole => .same (.refl p) h
  | .lam c => .lam (exch h c)
  | .appL c x => .app (exch h c) (.refl x)
  | .appR f c => .app (.refl f) (exch h c)
  | .iteC c t e => .ite (exch h c) (.refl t) (.refl e)
  | .iteT c t e => .ite (.refl c) (exch h t) (.refl e)
  | .iteE c t e => .ite (.refl c) (.refl t) (exch h e)
  | .un _ c => .un (exch h c)
  | .binL _ c b => .bin (exch h c) (.refl b)
  | .binR _ a c => .bin (.refl a) (exch h c)
theorem RX.data {d : Data A} {r : Res A} (h : RX (.val d.toVal) r) : r = .val d.toVal := by
  cases h with | val h => rw [VX.data_eq h]
/-- **Equals may be put for equals**, anywhere in any program. -/
theorem equals_for_equals {p q : Prog A} (h : Same p q) (C : Ctx A) (d : Data A) :
    Ev .nil (C.fill p) (.val d.toVal) ↔ Ev .nil (C.fill q) (.val d.toVal) := by
  have one : ∀ {p q : Prog A}, Same p q → Ev .nil (C.fill p) (.val d.toVal) → Ev .nil (C.fill q) (.val d.toVal) := by
    intro p q h k
    obtain ⟨r, a, b⟩ := exchanged k (C.exch h) .nil
    rwa [b.data] at a
  exact ⟨one h, one fun ρ r => (h ρ r).symm⟩
/-- **No program can tell apart two functions that give the same on every argument.**
Variable 0 of `P` is the function. -/
theorem functions_alike {b b' : Prog A} {ρ ρ' : Env A} (h : SameFn b ρ b' ρ') (P : Prog A) (d : Data A) :
    Ev (.cons (.fn b ρ) .nil) P (.val d.toVal) ↔ Ev (.cons (.fn b' ρ') .nil) P (.val d.toVal) := by
  have one : ∀ {b b' : Prog A} {ρ ρ' : Env A}, SameFn b ρ b' ρ' → Ev (.cons (.fn b ρ) .nil) P (.val d.toVal) →
      Ev (.cons (.fn b' ρ') .nil) P (.val d.toVal) := by
    intro b b' ρ ρ' h k
    obtain ⟨r, a, c⟩ := exchanged k (.refl P) (.cons (.same (.self _) h) .nil)
    rwa [c.data] at a
  exact ⟨one h, one fun w r => (h w r).symm⟩
/-- There are such: giving the argument back, and handing it to a function that does. -/
theorem written_otherwise : ∃ b b' : Prog A, b ≠ b' ∧ SameFn b .nil b' .nil := by
  refine ⟨.var 0, .app (.lam (.var 0)) (.var 0), by simp, fun w r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · cases Ev.one h (.var : Ev _ _ (.val w)); exact .app .lam .var .var
  · cases Ev.one h (.app .lam (.var : Ev _ _ (.val w)) .var); exact .var

#print axioms equals_for_equals
#print axioms functions_alike
#print axioms written_otherwise
end Kamea.Lisp
