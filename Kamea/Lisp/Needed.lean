import Kamea.Lisp.Tower

/-! # Which forms are needed
The Lisp has ten forms: `quote`, variables, `lambda`, application, `if`, `car`, `cdr`,
`pair?`, `cons` and `eq?`.

* `all_needed`: **an interpreter for the Lisp, written in the Lisp, uses every one of them.**
  An interpreter here is any program that, given a closed program written as data, gives the
  same function-free values (`Interprets`). `self_interprets`: the one in `Kamea/Lisp/Tower.lean` is one.
* `no_way_round`: so no form but `quote` and application, which the statement itself uses, can
  be translated away, piece by piece. For those two, `only_true_false` and `always_ends`:
  without `quote` the only atoms to be had are true and false, and without application every
  program ends.

How it is shown. Seven forms are ways of looking: `quote`, a variable, `if`, `car`, `cdr`,
`pair?`, `eq?`. Leave one out, and two inputs that differ only in what it would have shown
lead to answers that differ only in the same way (`same_look`). `cons` and application are ways
of growing: without either, an answer is hardly deeper than the input, and some programs
have answers that are (`deep_program`). Without `lambda` there are no functions.

This rests on how programs are written as data: the name of a form is the first part of a
pair, and a value stands for itself. If values were marked instead, as in `Kamea/Lisp/Explicit.lean`, the
argument for `pair?` would not go through. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace Kamea.Lisp
open Names

inductive Kind | quote | var | lam | app | ite | un (o : Un) | bin (o : Bin)
  deriving DecidableEq
section
variable {A : Type}
/-- Is the form anywhere in the program? -/
def uses (k : Kind) : Prog A → Bool
  | .quote _ => k = .quote
  | .var _ => k = .var
  | .lam b => k = .lam || uses k b
  | .app f x => k = .app || uses k f || uses k x
  | .ite c t e => k = .ite || uses k c || uses k t || uses k e
  | .un o a => k = .un o || uses k a
  | .bin o a b => k = .bin o || uses k a || uses k b
end
variable {A : Type} [DecidableEq A] [Truth A] [Names A]

/-- The program `E` put to work on `p`. -/
def run' (E p : Prog A) : Prog A := .app (.app E (.quote (rep p))) falseP
def Interprets (E : Prog A) : Prop :=
  ∀ (p : Prog A) (d : Data A), closedAt 0 p → (Ev .nil (run' E p) (.val d.toVal) ↔ Ev .nil p (.val d.toVal))

/-! ## Looking -/
/-- What two values may differ in and still look the same without the form `X`. -/
structure Look (A : Type) where
  X : Kind
  same : A → A → Prop
  left : Prop
  right : Prop
  mixed : Prop
  held : Prop
mutual
inductive Alike (S : Look A) : Val A → Val A → Prop
  | atom {a b} : S.same a b → Alike S (.atom a) (.atom b)
  | pair {x y x' y'} : (S.left → Alike S x x') → (S.right → Alike S y y') → Alike S (.pair x y) (.pair x' y')
  | ap {a x y} : S.mixed → Alike S (.atom a) (.pair x y)
  | pa {a x y} : S.mixed → Alike S (.pair x y) (.atom a)
  | fn {b ρ ρ'} : uses S.X b = false → (S.held → AlikeE S ρ ρ') → Alike S (.fn b ρ) (.fn b ρ')
inductive AlikeE (S : Look A) : Env A → Env A → Prop
  | nil : AlikeE S .nil .nil
  | cons {v v' ρ ρ'} : Alike S v v' → AlikeE S ρ ρ' → AlikeE S (.cons v ρ) (.cons v' ρ')
end
/-- Every form but `X` keeps alike what is alike. -/
structure Look.Good (S : Look A) : Prop where
  quote : S.X ≠ .quote → ∀ a, S.same a a
  var : S.X ≠ .var → S.held
  ite : S.X ≠ .ite → ∀ a b, S.same a b → (a = Truth.tt → b = Truth.tt) ∧ (a = Truth.ff → b = Truth.ff)
  car : S.X ≠ .un .car → S.left
  cdr : S.X ≠ .un .cdr → S.right
  pairp : S.X ≠ .un .pairp → ¬ S.mixed ∧ S.same Truth.tt Truth.tt ∧ S.same Truth.ff Truth.ff
  eq : S.X ≠ .bin .eq → ∀ a b c d, S.same a c → S.same b d →
    S.same (if a = b then Truth.tt else Truth.ff) (if c = d then Truth.tt else Truth.ff)

section
variable {S : Look A}
theorem Alike.data (h : ∀ a, S.same a a) : ∀ d : Data A, Alike S d.toVal d.toVal
  | .atom a => .atom (h a)
  | .pair x y => .pair (fun _ => data h x) (fun _ => data h y)
theorem AlikeE.get {ρ ρ' : Env A} (h : AlikeE S ρ ρ') : ∀ {i v v'}, ρ.get i = .val v → ρ'.get i = .val v' →
    Alike S v v' := by
  induction h using AlikeE.rec (motive_1 := fun _ _ _ => True) with
  | nil => intro i v v' e; cases i <;> simp [Env.get] at e
  | cons h _ _ ih =>
    intro i v v' e e'
    cases i with
    | zero => simp only [Env.get, Res.val.injEq] at e e'; subst e; subst e'; exact h
    | succ i => exact ih e e'
  | _ => trivial
/-- **Leave a form out, and what looks the same without it is treated the same**: where both
runs give a value, the values look the same. -/
theorem same_look (G : S.Good) {ρ : Env A} {p : Prog A} {r : Res A} (h : Ev ρ p r) :
    ∀ {v}, r = .val v → ∀ {ρ' v'}, uses S.X p = false → (S.held → AlikeE S ρ ρ') →
      Ev ρ' p (.val v') → Alike S v v' := by
  have tr : ∀ {o : Bool}, truth (A := A) o = .atom (if o then Truth.tt else Truth.ff) := rfl
  induction h with
  | @quote ρ d =>
    intro v e ρ' v' u hρ k; cases e; cases k
    exact .data (G.quote (by simpa [uses] using u)) d
  | @var ρ i =>
    intro v e ρ' v' u hρ k
    generalize hr : Res.val v' = r' at k
    cases k
    exact (hρ (G.var (by simpa [uses] using u))).get e hr.symm
  | lam =>
    intro v e ρ' v' u hρ k; cases e; cases k
    simp only [uses, Bool.or_eq_false_iff] at u; exact .fn u.2 hρ
  | app _ _ _ i1 i2 i3 =>
    intro v e ρ' v' u hρ k
    simp only [uses, Bool.or_eq_false_iff] at u
    cases k with
    | app k1 k2 k3 =>
    cases i1 rfl u.1.2 hρ k1 with
    | fn hb hσ => exact i3 e hb (fun hh => .cons (i2 rfl u.2 hρ k2) (hσ hh)) k3
  | app_e1 _ _ => intro v e; cases e
  | app_e2 _ _ _ _ => intro v e; cases e
  | app_no _ _ _ _ _ => intro v e; cases e
  | ite_e _ _ => intro v e; cases e
  | ite_bad _ _ _ _ => intro v e; cases e
  | ite_no _ _ i1 i2 =>
    intro v e ρ' v' u hρ k
    simp only [uses, Bool.or_eq_false_iff, decide_eq_false_iff_not] at u
    cases k with
    | ite_no _ k2 => exact i2 e u.2 hρ k2
    | ite_yes k1 _ =>
      cases i1 rfl u.1.1.2 hρ k1 with
      | atom q => exact absurd ((G.ite u.1.1.1 _ _ q).2 rfl) Truth.ne
  | ite_yes _ _ i1 i2 =>
    intro v e ρ' v' u hρ k
    simp only [uses, Bool.or_eq_false_iff, decide_eq_false_iff_not] at u
    cases k with
    | ite_yes _ k2 => exact i2 e u.1.2 hρ k2
    | ite_no k1 _ =>
      cases i1 rfl u.1.1.2 hρ k1 with
      | atom q => exact absurd ((G.ite u.1.1.1 _ _ q).1 rfl).symm Truth.ne
  | @un ρ o a w _ i1 =>
    intro v e ρ' v' u hρ k
    simp only [uses, Bool.or_eq_false_iff, decide_eq_false_iff_not] at u
    generalize hr : Res.val v' = r' at k
    cases k with
    | un_e _ => cases hr
    | un k1 =>
    have q := i1 rfl u.2 hρ k1
    cases o with
    | car => cases q <;> cases e <;> cases hr
             exact (by assumption : S.left → _) (G.car u.1)
    | cdr => cases q <;> cases e <;> cases hr
             exact (by assumption : S.right → _) (G.cdr u.1)
    | pairp =>
      obtain ⟨g1, g2, g3⟩ := G.pairp u.1
      cases q <;> cases e <;> cases hr <;> first
        | exact .atom g2
        | exact .atom g3
        | exact absurd (by assumption) g1
  | un_e _ _ => intro v e; cases e
  | @bin ρ o a b w w' _ _ i1 i2 =>
    intro v e ρ' v' u hρ k
    simp only [uses, Bool.or_eq_false_iff, decide_eq_false_iff_not] at u
    generalize hr : Res.val v' = r' at k
    cases k with
    | bin_e1 _ => cases hr
    | bin_e2 _ _ => cases hr
    | bin k1 k2 =>
    have q := i1 rfl u.1.2 hρ k1
    have q' := i2 rfl u.2 hρ k2
    cases o with
    | cons => cases e; cases hr; exact .pair (fun _ => q) (fun _ => q')
    | eq =>
      cases q <;> cases q' <;> cases e <;> cases hr
      simp only [truth, decide_eq_true_eq]
      exact .atom (G.eq u.1.1 _ _ _ _ (by assumption) (by assumption))
  | bin_e1 _ _ => intro v e; cases e
  | bin_e2 _ _ _ _ => intro v e; cases e

theorem run_alike (G : S.Good) (hff : S.same Truth.ff Truth.ff) {E p p' : Prog A} (u : uses S.X E = false)
    (hp : S.held → Alike S (rep p).toVal (rep p').toVal) {v v' : Val A} (h : Ev .nil (run' E p) (.val v))
    (h' : Ev .nil (run' E p') (.val v')) : Alike S v v' := by
  cases h with | app a1 a2 a3 => cases a1 with | app b1 b2 b3 =>
  cases h' with | app c1 c2 c3 => cases c1 with | app d1 d2 d3 =>
  cases a2; cases b2; cases c2; cases d2
  cases same_look G b1 rfl u (fun _ => .nil) d1 with | fn hb hσ =>
  cases same_look G b3 rfl hb (fun hh => .cons (hp hh) (hσ hh)) d3 with | fn hc hτ =>
  exact same_look G a3 rfl hc (fun hh => .cons (.atom hff) (hτ hh)) c3
/-- Two programs that look the same as data, with answers that do not. -/
theorem needed (G : S.Good) (hff : S.same Truth.ff Truth.ff) {E : Prog A} (I : Interprets E) (p p' : Prog A)
    {d d' : Data A} (hc : closedAt 0 p) (hc' : closedAt 0 p') (h : Ev .nil p (.val d.toVal))
    (h' : Ev .nil p' (.val d'.toVal)) (hp : S.held → Alike S (rep p).toVal (rep p').toVal)
    (hd : ¬ Alike S d.toVal d'.toVal) : uses S.X E = true := by
  cases u : uses S.X E with
  | true => rfl
  | false => exact (hd (run_alike G hff u hp ((I _ _ hc).2 h) ((I _ _ hc').2 h'))).elim
end

/-! ## The seven ways of looking -/
def tD : Data A := .atom Truth.tt
def fD : Data A := .atom Truth.ff
/-- An `un` form at work on a constant. -/
def at1 (o : Un) (d : Data A) : Prog A := .un o (.quote d)
theorem ev_at1 {o : Un} {d : Data A} {v : Val A} (h : o.on d.toVal = .val v) : Ev .nil (at1 o d) (.val v) :=
  h ▸ .un .quote
variable {E : Prog A}

theorem var_needed (I : Interprets E) : uses .var E = true := by
  let S : Look A := ⟨.var, Eq, True, True, False, False⟩
  refine needed (S := S) (p := .quote tD) (p' := .quote fD) (d := tD) (d' := fD) ?_ rfl I trivial trivial
    .quote .quote ?_ ?_
  · constructor <;> simp +contextual [S]
  · exact fun h => h.elim  -- the inputs differ, but cannot be got at
  · intro h; cases h with | atom h => exact Truth.ne h
theorem ite_needed (I : Interprets E) : uses .ite E = true := by
  let S : Look A := ⟨.ite, fun _ _ => True, True, True, False, True⟩
  refine needed (S := S) (p := at1 .car (.pair tD (.pair tD tD))) (p' := at1 .cdr (.pair tD (.pair tD tD)))
    (d := tD) (d' := .pair tD tD) ?_ trivial I trivial trivial (ev_at1 rfl) (ev_at1 rfl) ?_ ?_
  · constructor <;> simp [S]
  · exact fun _ => .pair (fun _ => .atom trivial) fun _ => .data (fun _ => trivial) (.pair _ _)
  · intro h; cases h with | ap h => exact h
theorem car_needed (I : Interprets E) : uses (.un .car) E = true := by
  let S : Look A := ⟨.un .car, Eq, False, True, False, True⟩
  refine needed (S := S) (p := at1 .car (.pair tD fD)) (p' := at1 .cdr (.pair tD fD))
    (d := tD) (d' := fD) ?_ rfl I trivial trivial (ev_at1 rfl) (ev_at1 rfl) ?_ ?_
  · constructor <;> simp +contextual [S]
  · exact fun _ => .pair (fun h => h.elim) fun _ => .data (fun _ => rfl) (.pair _ _)
  · intro h; cases h with | atom h => exact Truth.ne h
theorem cdr_needed (I : Interprets E) : uses (.un .cdr) E = true := by
  let S : Look A := ⟨.un .cdr, Eq, True, False, False, True⟩
  refine needed (S := S) (p := .quote tD) (p' := .quote fD) (d := tD) (d' := fD) ?_ rfl I trivial trivial
    .quote .quote ?_ ?_
  · constructor <;> simp +contextual [S]
  · exact fun _ => .pair (fun _ => .atom rfl) fun h => h.elim
  · intro h; cases h with | atom h => exact Truth.ne h
theorem pairp_needed (I : Interprets E) : uses (.un .pairp) E = true := by
  let S : Look A := ⟨.un .pairp, Eq, True, True, True, True⟩
  refine needed (S := S) (p := at1 .pairp tD) (p' := at1 .pairp (.pair tD tD)) (d := fD) (d' := tD) ?_ rfl I
    trivial trivial (ev_at1 rfl) (ev_at1 rfl) ?_ ?_
  · constructor <;> simp +contextual [S]
  · exact fun _ => .pair (fun _ => .atom rfl) fun _ => .pair (fun _ => .atom rfl) fun _ => .ap trivial
  · intro h; cases h with | atom h => exact Truth.ne h.symm

/-- Of the names of `car`, `cdr`, `pair?`, `cons` and `eq?`, two that are neither true nor
false, for two programs alike but for the name and unlike in what they give. -/
def cc : Data A := .pair fD (.pair tD tD)
def Plain2 (f : Form) : Prop := name f ≠ (Truth.tt : A) ∧ name f ≠ (Truth.ff : A)
theorem two_names (P : Prop)
    (h : ∀ o o' : Un, o ≠ o' → Plain2 (A := A) o.form → Plain2 (A := A) o'.form → P)
    (h' : Plain2 (A := A) .cons → Plain2 (A := A) .eq → P) : P := by
  have ne : ∀ {f g : Form} {a : A}, name f = a → f ≠ g → name g ≠ a := fun e n k => n (inj (e.trans k.symm))
  have em : ∀ f, Plain2 (A := A) f ∨ (name f : A) = Truth.tt ∨ (name f : A) = Truth.ff := fun f => by
    by_cases h : (name f : A) = Truth.tt
    · exact .inr (.inl h)
    · by_cases k : (name f : A) = Truth.ff
      · exact .inr (.inr k)
      · exact .inl ⟨h, k⟩
  rcases em .car with a | a | a <;> rcases em .cdr with b | b | b <;> rcases em .pairp with c | c | c <;> first
    | exact h .car .cdr (by simp) a b
    | exact h .car .pairp (by simp) a c
    | exact h .cdr .pairp (by simp) b c
    | exact absurd (inj (a.trans b.symm)) (by simp)
    | exact absurd (inj (b.trans c.symm)) (by simp)
    | exact absurd (inj (a.trans c.symm)) (by simp)
    | exact h' ⟨ne a (by simp), ne b (by simp)⟩ ⟨ne a (by simp), ne b (by simp)⟩
    | exact h' ⟨ne b (by simp), ne a (by simp)⟩ ⟨ne b (by simp), ne a (by simp)⟩
    | exact h' ⟨ne a (by simp), ne c (by simp)⟩ ⟨ne a (by simp), ne c (by simp)⟩
    | exact h' ⟨ne c (by simp), ne a (by simp)⟩ ⟨ne c (by simp), ne a (by simp)⟩
    | exact h' ⟨ne b (by simp), ne c (by simp)⟩ ⟨ne b (by simp), ne c (by simp)⟩
    | exact h' ⟨ne c (by simp), ne b (by simp)⟩ ⟨ne c (by simp), ne b (by simp)⟩
def out1 : Un → Data A | .car => fD | .cdr => .pair tD tD | .pairp => tD
theorem out1_is (o : Un) : o.on (cc (A := A)).toVal = .val (out1 o).toVal := by cases o <;> rfl
theorem out1_ne {S : Look A} (hm : ¬ S.mixed) (h : ¬ S.same Truth.ff Truth.tt) (h' : ¬ S.same Truth.tt Truth.ff) :
    ∀ {o o' : Un}, o ≠ o' → ¬ Alike S (out1 (A := A) o).toVal (out1 o').toVal := by
  intro o o' ne k
  cases o <;> cases o' <;> first | exact ne rfl | (cases k <;> contradiction)
/-- The same argument for `eq?` and `quote`, which differ in what counts as the same atom. -/
theorem by_names (X : Kind) (I : Interprets E) (same : Form → Form → A → A → Prop)
    (G : ∀ f g, f ≠ g → Plain2 (A := A) f → Plain2 (A := A) g → (⟨X, same f g, True, True, False, True⟩ : Look A).Good)
    (h1 : ∀ f g, Plain2 (A := A) f → Plain2 (A := A) g → same f g (name f) (name g)) (h2 : ∀ f g h, h ≠ f → h ≠ g → same f g (name h) (name h))
    (ht : ∀ f g, Plain2 (A := A) f → Plain2 (A := A) g → same f g Truth.tt Truth.tt ∧ same f g Truth.ff Truth.ff ∧
      ¬ same f g Truth.tt Truth.ff ∧ ¬ same f g Truth.ff Truth.tt) : uses X E = true := by
  apply two_names (A := A)
  · intro o o' ne p p'
    obtain ⟨t1, t2, t3, t4⟩ := ht _ _ p p'
    have hf : o.form ≠ o'.form := by cases o <;> cases o' <;> first | exact absurd rfl ne | simp [Un.form]
    have hq : ∀ o : Un, Form.quote ≠ o.form := by intro o; cases o <;> simp [Un.form]
    refine needed (S := ⟨X, same o.form o'.form, True, True, False, True⟩) (p := at1 o cc) (p' := at1 o' cc)
      (G _ _ hf p p') t2 I trivial trivial (ev_at1 (out1_is o)) (ev_at1 (out1_is o')) ?_ (out1_ne id t4 t3 ne)
    exact fun _ => .pair (fun _ => .atom (h1 _ _ p p')) fun _ => .pair (fun _ => .atom (h2 _ _ _ (hq _) (hq _)))
      fun _ => .pair (fun _ => .atom t2) fun _ => .pair (fun _ => .atom t1) fun _ => .atom t1
  · intro p p'
    obtain ⟨t1, t2, t3, t4⟩ := ht _ _ p p'
    have q : Alike ⟨X, same .cons .eq, True, True, False, True⟩ (rep (.quote (tD (A := A)))).toVal
        (rep (.quote (tD (A := A)))).toVal :=
      .pair (fun _ => .atom (h2 _ _ .quote (by simp) (by simp))) fun _ => .atom t1
    refine needed (S := ⟨X, same .cons .eq, True, True, False, True⟩) (p := .bin .cons (.quote tD) (.quote tD))
      (p' := .bin .eq (.quote tD) (.quote tD)) (d := .pair tD tD) (d' := tD)
      (G _ _ (by simp) p p') t2 I ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ (.bin .quote .quote) ?_ ?_ ?_
    · have : Ev .nil (.bin .eq (.quote tD) (.quote tD) : Prog A) (Bin.on .eq (tD (A := A)).toVal (tD (A := A)).toVal) :=
        .bin .quote .quote
      simpa [Bin.on, tD, Data.toVal, truth] using this
    · exact fun _ => .pair (fun _ => .atom (h1 _ _ p p')) fun _ => .pair (fun _ => q) fun _ => q
    · intro k; cases k with | pa k => exact k
theorem eq_needed (I : Interprets E) : uses (.bin .eq) E = true := by
  refine by_names (.bin .eq) I (fun f g a b => a = b ∨ (Plain2 (A := A) f ∧ Plain2 (A := A) g ∧ a = name f ∧ b = name g))
    ?_ ?_ ?_ ?_
  · intro f g _ hf hg
    constructor <;> simp +contextual
    rintro a b (rfl | ⟨_, _, rfl, rfl⟩)
    · exact ⟨id, id⟩
    · exact ⟨fun k => (hf.1 k).elim, fun k => (hf.2 k).elim⟩
  · exact fun _ _ hf hg => .inr ⟨hf, hg, rfl, rfl⟩
  · exact fun _ _ _ _ _ => .inl rfl
  · intro f g hf hg
    refine ⟨.inl rfl, .inl rfl, ?_, ?_⟩
    · rintro (k | ⟨_, _, k, _⟩); exacts [Truth.ne k, hf.1 k.symm]
    · rintro (k | ⟨_, _, k, _⟩); exacts [Truth.ne k.symm, hf.2 k.symm]
def swap' (f g : Form) (a : A) : A := if a = name f then name g else if a = name g then name f else a
theorem swap_swap (f g : Form) (a : A) : swap' f g (swap' f g a) = a := by
  unfold swap'; by_cases h : a = name f
  · by_cases k : (name g : A) = name f <;> simp [h, k]
  · by_cases k : a = name g <;> simp [h, k]
theorem quote_needed (I : Interprets E) : uses .quote E = true := by
  have fix : ∀ {f g : Form} {a : A}, a ≠ name f → a ≠ name g → swap' f g a = a := fun h h' => by simp [swap', h, h']
  refine by_names .quote I (fun f g a b => b = swap' f g a) ?_ ?_ ?_ ?_
  · intro f g _ hf hg
    have t : swap' f g (Truth.tt : A) = Truth.tt := fix hf.1.symm hg.1.symm
    have u : swap' f g (Truth.ff : A) = Truth.ff := fix hf.2.symm hg.2.symm
    constructor
    · simp
    · simp
    · rintro _ a b rfl; exact ⟨fun k => by rw [k, t], fun k => by rw [k, u]⟩
    · simp
    · simp
    · exact fun _ => ⟨id, t.symm, u.symm⟩
    · rintro _ a b _ _ rfl rfl
      by_cases e : a = b
      · simp [e, t]
      · have : swap' f g a ≠ swap' f g b := fun k => e (by rw [← swap_swap f g a, k, swap_swap])
        simp [e, this, u]
  · intro f g _ _; simp [swap']
  · intro f g h h1 h2; exact (fix (fun k => h1 (inj k)) (fun k => h2 (inj k))).symm
  · intro f g hf hg
    have t : swap' f g (Truth.tt : A) = Truth.tt := fix hf.1.symm hg.1.symm
    have u : swap' f g (Truth.ff : A) = Truth.ff := fix hf.2.symm hg.2.symm
    simp [t, u, Truth.ne, (Truth.ne (A := A)).symm]

/-! ## Growing -/
def Data.ht : Data A → Nat | .atom _ => 0 | .pair x y => max x.ht y.ht + 1
/-- How much deeper than its variables a program without application can build. -/
def gr : Prog A → Nat
  | .quote d => d.ht
  | .var _ => 0
  | .lam b => gr b
  | .app f x => max (gr f) (gr x)
  | .ite c t e => max (gr c) (max (gr t) (gr e))
  | .un _ a => gr a
  | .bin .cons a b => max (gr a) (gr b) + 1
  | .bin .eq a b => max (gr a) (gr b)
mutual
def Val.ht : Val A → Nat | .atom _ => 0 | .pair x y => max x.ht y.ht + 1 | .fn b ρ => ρ.ht + gr b
def Env.ht : Env A → Nat | .nil => 0 | .cons v ρ => max v.ht ρ.ht
end
theorem ht_data : ∀ d : Data A, d.toVal.ht = d.ht
  | .atom _ => rfl | .pair x y => by simp [Data.toVal, Val.ht, Data.ht, ht_data x, ht_data y]
mutual
/-- No function in it uses the form `X`. -/
def Free (X : Kind) : Val A → Prop
  | .atom _ => True | .pair x y => Free X x ∧ Free X y | .fn b ρ => uses X b = false ∧ FreeE X ρ
def FreeE (X : Kind) : Env A → Prop | .nil => True | .cons v ρ => Free X v ∧ FreeE X ρ
end
theorem free_data {X : Kind} : ∀ d : Data A, Free X d.toVal
  | .atom _ => trivial | .pair x y => ⟨free_data x, free_data y⟩
theorem free_get {X : Kind} : ∀ {ρ : Env A} {i v}, FreeE X ρ → ρ.get i = .val v → Free X v
  | .nil, i, _, _, e => by cases i <;> cases e
  | .cons _ _, 0, _, h, e => by cases e; exact h.1
  | .cons _ _, _+1, _, h, e => free_get h.2 e
theorem ht_get : ∀ {ρ : Env A} {i v}, ρ.get i = .val v → v.ht ≤ ρ.ht
  | .nil, i, _, e => by cases i <;> cases e
  | .cons _ _, 0, _, e => by cases e; simp only [Env.ht]; omega
  | .cons _ ρ, _+1, _, e => by have := ht_get (ρ := ρ) e; simp only [Env.ht]; omega
/-- What a program that lacks `X` gives lacks `X`. -/
theorem free_ev {X : Kind} {ρ : Env A} {p : Prog A} {r : Res A} (h : Ev ρ p r) :
    ∀ {v}, r = .val v → uses X p = false → FreeE X ρ → Free X v := by
  induction h with
  | quote => intro v e _ _; cases e; exact free_data _
  | var => intro v e _ hρ; exact free_get hρ e
  | lam => intro v e u hρ; cases e; simp only [uses, Bool.or_eq_false_iff] at u; exact ⟨u.2, hρ⟩
  | app _ _ _ i1 i2 i3 =>
    intro v e u hρ; simp only [uses, Bool.or_eq_false_iff] at u
    have q := i1 rfl u.1.2 hρ
    exact i3 e q.1 ⟨i2 rfl u.2 hρ, q.2⟩
  | ite_no _ _ _ i => intro v e u hρ; simp only [uses, Bool.or_eq_false_iff] at u; exact i e u.2 hρ
  | ite_yes _ _ _ i => intro v e u hρ; simp only [uses, Bool.or_eq_false_iff] at u; exact i e u.1.2 hρ
  | @un ρ o a w _ i =>
    intro v e u hρ; simp only [uses, Bool.or_eq_false_iff] at u
    have q := i rfl u.2 hρ
    cases o <;> cases w <;> cases e <;> first | exact q.1 | exact q.2 | trivial
  | @bin ρ o a b w w' _ _ i1 i2 =>
    intro v e u hρ; simp only [uses, Bool.or_eq_false_iff] at u
    cases o with
    | cons => cases e; exact ⟨i1 rfl u.1.2 hρ, i2 rfl u.2 hρ⟩
    | eq => cases w <;> cases w' <;> cases e; trivial
  | _ => intro v e; cases e
/-- Without application, an answer is deeper than the variables by a fixed amount at most. -/
theorem app_free_ht {ρ : Env A} {p : Prog A} {r : Res A} (h : Ev ρ p r) :
    ∀ {v}, r = .val v → uses .app p = false → v.ht ≤ ρ.ht + gr p := by
  induction h with
  | quote => intro v e _; cases e; simp only [ht_data, gr]; omega
  | var => intro v e _; have := ht_get e; simp only [gr]; omega
  | lam => intro v e u; cases e; simp [Val.ht, gr]
  | app => intro v e u; simp [uses] at u
  | ite_no _ _ _ i => intro v e u; simp only [uses, Bool.or_eq_false_iff] at u; have := i e u.2; simp only [gr]; omega
  | ite_yes _ _ _ i => intro v e u; simp only [uses, Bool.or_eq_false_iff] at u; have := i e u.1.2; simp only [gr]; omega
  | @un ρ o a w _ i =>
    intro v e u; simp only [uses, Bool.or_eq_false_iff] at u
    have q := i rfl u.2
    cases o <;> cases w <;> cases e <;> simp only [truth, Val.ht, gr] at q ⊢ <;> omega
  | @bin ρ o a b w w' _ _ i1 i2 =>
    intro v e u; simp only [uses, Bool.or_eq_false_iff] at u
    have q := i1 rfl u.1.2; have q' := i2 rfl u.2
    cases o with
    | cons => cases e; simp only [Val.ht, gr]; omega
    | eq => cases w <;> cases w' <;> cases e; exact Nat.zero_le _
  | _ => intro v e; cases e
mutual
/-- Pairs no deeper than `n`; in functions, no deeper than `m`, and the same of what they write. -/
def Low (m : Nat) : Nat → Val A → Prop
  | _, .atom _ => True
  | n, .pair x y => ∃ k, n = k+1 ∧ Low m k x ∧ Low m k y
  | _, .fn b ρ => gr b ≤ m ∧ LowE m ρ
def LowE (m : Nat) : Env A → Prop | .nil => True | .cons v ρ => Low m m v ∧ LowE m ρ
end
theorem Low.mono {m : Nat} : ∀ {v : Val A} {n n' : Nat}, n ≤ n' → Low m n v → Low m n' v
  | .atom _, _, _, _, _ => by simp [Low]
  | .pair x y, n, n', h, q => by
    simp only [Low] at q ⊢; obtain ⟨k, rfl, a, b⟩ := q
    exact ⟨n'-1, by omega, Low.mono (by omega) a, Low.mono (by omega) b⟩
  | .fn _ _, _, _, _, q => by simpa only [Low] using q
theorem low_data {m : Nat} : ∀ {d : Data A} {n : Nat}, Low m n d.toVal ↔ d.ht ≤ n
  | .atom _, _ => by simp [Data.toVal, Low, Data.ht]
  | .pair x y, n => by
    simp only [Data.toVal, Low, Data.ht, low_data]
    exact ⟨fun ⟨k, a, b, c⟩ => by omega, fun h => ⟨n-1, by omega, by omega, by omega⟩⟩
theorem low_get {m : Nat} : ∀ {ρ : Env A} {i v}, LowE m ρ → ρ.get i = .val v → Low m m v
  | .nil, i, _, _, e => by cases i <;> cases e
  | .cons _ _, 0, _, h, e => by simp only [LowE] at h; cases e; exact h.1
  | .cons _ _, _+1, _, h, e => by simp only [LowE] at h; exact low_get h.2 e
/-- Without `cons`, an answer is no deeper than the variables and what the program writes. -/
theorem cons_free_low {m : Nat} {ρ : Env A} {p : Prog A} {r : Res A} (h : Ev ρ p r) :
    ∀ {v}, r = .val v → uses (.bin .cons) p = false → FreeE (.bin .cons) ρ → gr p ≤ m → LowE m ρ → Low m m v := by
  induction h with
  | quote => intro v e _ _ g _; cases e; exact low_data.2 g
  | var => intro v e _ _ _ hρ; exact low_get hρ e
  | lam => intro v e _ _ g hρ; cases e; simp only [Low]; exact ⟨g, hρ⟩
  | app h1 h2 _ i1 i2 i3 =>
    intro v e u f g hρ; simp only [uses, Bool.or_eq_false_iff] at u; simp only [gr] at g
    have q := i1 rfl u.1.2 f (by omega) hρ
    have fq := free_ev h1 rfl u.1.2 f
    simp only [Low] at q
    exact i3 e fq.1 ⟨free_ev h2 rfl u.2 f, fq.2⟩ q.1 (by simp only [LowE]; exact ⟨i2 rfl u.2 f (by omega) hρ, q.2⟩)
  | ite_no _ _ _ i =>
    intro v e u f g hρ; simp only [uses, Bool.or_eq_false_iff] at u; simp only [gr] at g; exact i e u.2 f (by omega) hρ
  | ite_yes _ _ _ i =>
    intro v e u f g hρ; simp only [uses, Bool.or_eq_false_iff] at u; simp only [gr] at g; exact i e u.1.2 f (by omega) hρ
  | @un ρ o a w _ i =>
    intro v e u f g hρ; simp only [uses, Bool.or_eq_false_iff] at u; simp only [gr] at g
    have q := i rfl u.2 f g hρ
    cases o <;> cases w <;> cases e <;> simp only [Low] at q <;> first
      | (obtain ⟨k, hk, a, b⟩ := q; first | exact a.mono (by omega) | exact b.mono (by omega) | simp [truth, Low])
      | simp [truth, Low]
  | @bin ρ o a b w w' _ _ i1 i2 =>
    intro v e u f g hρ
    cases o with
    | cons => simp [uses] at u
    | eq => cases w <;> cases w' <;> cases e; simp [truth, Low]
  | _ => intro v e; cases e

/-- `x` with `true` put after it, `m` times over. -/
def nest : Nat → Prog A | 0 => .var 0 | m+1 => .bin .cons (nest m) (.quote tD)
def nestD : Nat → Data A → Data A | 0, d => d | m+1, d => .pair (nestD m d) tD
/-- **Some programs have answers deeper than themselves**, by as much as you like. -/
theorem deep_program (k : Nat) : ∃ (p : Prog A) (d : Data A), closedAt 0 p ∧ Ev .nil p (.val d.toVal) ∧
    (rep p).ht + k < d.ht := by
  have e : ∀ m (d : Data A) ρ, Ev (.cons d.toVal ρ) (nest m) (.val (nestD m d).toVal) := by
    intro m d ρ
    induction m with
    | zero => exact .var
    | succ m ih => exact .bin (o := .cons) ih .quote
  have c : ∀ m, closedAt 1 (nest (A := A) m) := by
    intro m; induction m with
    | zero => simp [nest, closedAt]
    | succ m ih => exact ⟨ih, trivial⟩
  have h : ∀ m (d : Data A), (nestD m d).ht = d.ht + m := by
    intro m d; induction m with
    | zero => rfl
    | succ m ih => simp only [nestD, Data.ht, ih, tD]; omega
  have h' : ∀ m, (rep (nest (A := A) m)).ht = 2*m + 1 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp only [nest, rep, Data.ht, ih, nm, tD]; omega
  let D : Data A := nestD (2*k+10) tD
  refine ⟨.app (.lam (nest (k+4))) (.quote D), nestD (k+4) D, ⟨c _, trivial⟩, .app .lam .quote (e _ _ _), ?_⟩
  simp only [rep, Data.ht, h, h', nm, D, tD]; omega

section
variable {E : Prog A}
theorem app_needed (I : Interprets E) : uses .app E = true := by
  cases u : uses .app E with
  | true => rfl
  | false =>
    obtain ⟨p, d, hc, h, k⟩ := deep_program (A := A) (gr E)
    have q := (I p d hc).2 h
    cases q with | app a1 a2 a3 => cases a1 with | app b1 b2 b3 =>
    cases a2; cases b2
    have f := free_ev b1 rfl u trivial
    have f' := free_ev b3 rfl f.1 ⟨free_data _, f.2⟩
    have l1 := app_free_ht b1 rfl u
    have l2 := app_free_ht b3 rfl f.1
    have l3 := app_free_ht a3 rfl f'.1
    simp only [Val.ht, Env.ht, ht_data, Data.ht] at l1 l2 l3
    omega
theorem cons_needed (I : Interprets E) : uses (.bin .cons) E = true := by
  cases u : uses (.bin .cons) E with
  | true => rfl
  | false =>
    obtain ⟨p, d, hc, h, k⟩ := deep_program (A := A) (gr E)
    have q := (I p d hc).2 h
    cases q with | app a1 a2 a3 => cases a1 with | app b1 b2 b3 =>
    cases a2; cases b2
    have f := free_ev b1 rfl u trivial
    have f' := free_ev b3 rfl f.1 ⟨free_data _, f.2⟩
    let m := (rep p).ht + gr E
    have l1 := cons_free_low (m := m) b1 rfl u trivial (by omega) (by simp [LowE])
    simp only [Low] at l1
    have l2 := cons_free_low b3 rfl f.1 ⟨free_data _, f.2⟩ l1.1
      (by simp only [LowE]; exact ⟨low_data.2 (by omega), l1.2⟩)
    simp only [Low] at l2
    have l3 := low_data.1 (cons_free_low a3 rfl f'.1 ⟨free_data (.atom _), f'.2⟩ l2.1
      (by simp only [LowE]; exact ⟨low_data.2 (by simp [Data.ht]), l2.2⟩))
    omega

/-! ## Without `lambda` there are no functions -/
mutual
def FnFree : Val A → Prop | .atom _ => True | .pair x y => FnFree x ∧ FnFree y | .fn _ _ => False
def FnFreeE : Env A → Prop | .nil => True | .cons v ρ => FnFree v ∧ FnFreeE ρ
end
theorem fnFree_data : ∀ d : Data A, FnFree d.toVal
  | .atom _ => trivial | .pair x y => ⟨fnFree_data x, fnFree_data y⟩
theorem no_lam {ρ : Env A} {p : Prog A} {r : Res A} (h : Ev ρ p r) :
    ∀ {v}, r = .val v → uses .lam p = false → FnFreeE ρ → FnFree v := by
  have get : ∀ {ρ : Env A} {i v}, FnFreeE ρ → ρ.get i = .val v → FnFree v := by
    intro ρ i; induction i generalizing ρ with
    | zero => intro v h e; cases ρ with | nil => cases e | cons _ _ => cases e; exact h.1
    | succ i ih => intro v h e; cases ρ with | nil => cases e | cons _ _ => exact ih h.2 e
  induction h with
  | quote => intro v e _ _; cases e; exact fnFree_data _
  | var => intro v e _ hρ; exact get hρ e
  | lam => intro v e u; simp [uses] at u
  | app _ _ _ i1 _ _ => intro v e u hρ; simp only [uses, Bool.or_eq_false_iff] at u; exact (i1 rfl u.1.2 hρ).elim
  | ite_no _ _ _ i => intro v e u hρ; simp only [uses, Bool.or_eq_false_iff] at u; exact i e u.2 hρ
  | ite_yes _ _ _ i => intro v e u hρ; simp only [uses, Bool.or_eq_false_iff] at u; exact i e u.1.2 hρ
  | @un ρ o a w _ i =>
    intro v e u hρ; simp only [uses, Bool.or_eq_false_iff] at u
    have q := i rfl u.2 hρ
    cases o <;> cases w <;> cases e <;> first | exact q.1 | exact q.2 | trivial
  | @bin ρ o a b w w' _ _ i1 i2 =>
    intro v e u hρ; simp only [uses, Bool.or_eq_false_iff] at u
    cases o with
    | cons => cases e; exact ⟨i1 rfl u.1.2 hρ, i2 rfl u.2 hρ⟩
    | eq => cases w <;> cases w' <;> cases e; trivial
  | _ => intro v e; cases e
theorem lam_needed (I : Interprets E) : uses .lam E = true := by
  cases u : uses .lam E with
  | true => rfl
  | false =>
    have q := (I (.quote tD) tD trivial).2 .quote
    cases q with | app a1 _ _ => cases a1 with | app b1 _ _ => exact (no_lam b1 rfl u trivial).elim

/-! ## All of them -/
/-- **An interpreter for the Lisp, written in it, uses every form.** -/
theorem all_needed (I : Interprets E) : ∀ k : Kind, uses k E = true
  | .quote => quote_needed I | .var => var_needed I | .lam => lam_needed I | .app => app_needed I
  | .ite => ite_needed I | .un .car => car_needed I | .un .cdr => cdr_needed I | .un .pairp => pairp_needed I
  | .bin .cons => cons_needed I | .bin .eq => eq_needed I
end
/-- And there is one. -/
theorem self_interprets : Interprets (.app self self : Prog A) :=
  fun _ d hc => tower_correct hc (.val d) 1
/-- **No form can be translated away**, whatever is put in its place, if constants stay as they
are, an application stays one, and programs keep their values. -/
theorem no_way_round (T : Prog A → Prog A) (hq : ∀ d, T (.quote d) = .quote d)
    (ha : ∀ f x, T (.app f x) = .app (T f) (T x))
    (hT : ∀ p (d : Data A), Ev .nil p (.val d.toVal) ↔ Ev .nil (T p) (.val d.toVal)) (k : Kind) :
    ∃ p, uses k (T p) = true := by
  refine ⟨.app self self, all_needed (fun p d hc => ?_) k⟩
  have e : T (run' (.app self self) p) = run' (T (.app self self)) p := by simp only [run', falseP, ha, hq]
  rw [← e]; exact (hT _ d).symm.trans (self_interprets p d hc)

/-! ## The two that the last statement leaves out -/
/-- Without application every program ends. -/
theorem always_ends : ∀ (p : Prog A) (ρ : Env A), uses .app p = false → ∃ r, Ev ρ p r := by
  intro p
  induction p with
  | quote d => exact fun _ _ => ⟨_, .quote⟩
  | var i => exact fun _ _ => ⟨_, .var⟩
  | lam b _ => exact fun _ _ => ⟨_, .lam⟩
  | app f x _ _ => intro ρ u; simp [uses] at u
  | ite c t e i1 i2 i3 =>
    intro ρ u; simp only [uses, Bool.or_eq_false_iff] at u
    obtain ⟨r, h⟩ := i1 ρ u.1.1.2
    cases r with
    | err e => exact ⟨_, .ite_e h⟩
    | val v =>
    by_cases a : v = .atom Truth.tt
    · subst a; obtain ⟨r, h'⟩ := i2 ρ u.1.2; exact ⟨r, .ite_yes h h'⟩
    by_cases b : v = .atom Truth.ff
    · subst b; obtain ⟨r, h'⟩ := i3 ρ u.2; exact ⟨r, .ite_no h h'⟩
    exact ⟨_, .ite_bad h a b⟩
  | un o a i =>
    intro ρ u; simp only [uses, Bool.or_eq_false_iff] at u
    obtain ⟨r, h⟩ := i ρ u.2
    cases r with | err e => exact ⟨_, .un_e h⟩ | val v => exact ⟨_, .un h⟩
  | bin o a b i1 i2 =>
    intro ρ u; simp only [uses, Bool.or_eq_false_iff] at u
    obtain ⟨r, h⟩ := i1 ρ u.1.2
    obtain ⟨r', h'⟩ := i2 ρ u.2
    cases r with
    | err e => exact ⟨_, .bin_e1 h⟩
    | val v => cases r' with | err e => exact ⟨_, .bin_e2 h h'⟩ | val w => exact ⟨_, .bin h h'⟩
/-- Without `quote` the only atoms to be had are true and false. -/
theorem only_true_false {p : Prog A} {a : A} (u : uses .quote p = false) (h : Ev .nil p (.val (.atom a))) :
    a = Truth.tt ∨ a = Truth.ff := by
  let S : Look A := ⟨.quote, fun a b => a = b ∧ (a = Truth.tt ∨ a = Truth.ff), True, True, False, True⟩
  have G : S.Good := by
    constructor <;> simp [S]
    intro a b _ _
    by_cases e : a = b
    · exact .inl fun h => absurd e h
    · exact .inr fun h => absurd h e
  cases same_look G h rfl u (fun _ => .nil) h with | atom q => exact q.2

#print axioms same_look
#print axioms all_needed
#print axioms self_interprets
#print axioms no_way_round
#print axioms always_ends
#print axioms only_true_false
end Kamea.Lisp
