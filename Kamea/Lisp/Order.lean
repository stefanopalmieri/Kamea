import Kamea.Lisp.Explicit

/-! # The order of evaluation, settled by the interpreter
`Kamea/Lisp/Explicit.lean` assumes that arguments, and the parts of a pair, are worked out before they
are used. Here a machine may put any of them off, each time as it likes (`Machine.may`), and
work it out when it is needed, or never. As before it does anything at all where the core is
silent.

* `same_in_any_order`: a program, ANY program, that has a value when everything is worked out
  first and no silent case is met has that value, and no other, on every machine.
* `explicit_in_any_order`: on every machine `explicit p` gives exactly what `p` gives in our
  language. The new half is that it gives nothing when `p` runs for ever: `explicit` calls
  itself only as the last thing it does, so nothing it has put off can hide an endless run.
* `explicit_settles_order`: so if it is right about the machine it runs on, the machine's
  language is ours. `ours_fits_order`: it is right about ours.
* `late_argument_found`, `late_first_found`, `late_second_found`: machines that may put off
  what has no value are found out.

What is put off is worked out afresh each time it is needed; a machine that remembers the
answer is not modelled. Whether the operator or the argument comes first is not a difference
the language can show, as nothing here changes anything but the value. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace Kamea.Lisp
open Names

/-! ## Machines that may put things off -/
mutual
/-- Values, some of whose parts are yet to be worked out (`wait`). -/
inductive Lz (A : Type) | atom (a : A) | pair (x y : Lz A) | fn (b : Prog A) (ρ : LE A)
  | wait (p : Prog A) (ρ : LE A)
inductive LE (A : Type) | nil | cons (l : Lz A) (ρ : LE A)
end
def LE.get {A : Type} : LE A → Nat → Option (Lz A)
  | .nil, _ => none | .cons l _, 0 => some l | .cons _ ρ, n+1 => ρ.get n
def Data.toLz {A : Type} : Data A → Lz A | .atom a => .atom a | .pair x y => .pair x.toLz y.toLz
inductive LSite (A : Type)
  | var (n : Nat) (ρ : LE A) | app (v w : Lz A) | ite (v : Lz A) | un (o : Un) (v : Lz A) | eq (v w : Lz A)
inductive Spot | arg | fst | snd
structure Machine (A : Type) where
  say : LSite A → Lz A → Prop
  pick : Lz A → Bool → Prop
  /-- May this be put off (`true`)? May it be worked out now (`false`)? -/
  may : Spot → LE A → Prog A → Bool → Prop
  some : ∀ s ρ p, ∃ b, may s ρ p b

variable {A : Type} [DecidableEq A] [Truth A] [Names A] [Marks A]
section
variable (M : Machine A)
def force (ap : LE A → Prog A → Lz A → Prop) : Lz A → Lz A → Prop
  | .wait p ρ, o => ap ρ p o
  | l, o => o = l
def lenter (ap : LE A → Prog A → Lz A → Prop) : Lz A → Lz A → Lz A → Prop
  | .fn b ρ, w, o => ap (.cons w ρ) b o
  | v, w, o => M.say (.app v w) o
def lun (ap : LE A → Prog A → Lz A → Prop) : Un → Lz A → Lz A → Prop
  | .car, .pair x _, o => force ap x o
  | .cdr, .pair _ y, o => force ap y o
  | .pairp, .pair _ _, o => o = .atom Truth.tt
  | .pairp, .atom _, o => o = .atom Truth.ff
  | u, v, o => M.say (.un u v) o
def leq : Lz A → Lz A → Lz A → Prop
  | .atom a, .atom b, o => o = .atom (if a = b then Truth.tt else Truth.ff)
  | v, w, o => M.say (.eq v w) o
/-- What stands for `x`: itself put off, or a value it gives (`now`). -/
def part (s : Spot) (ρ : LE A) (x : Prog A) (now : Lz A → Prop) (w : Lz A) : Prop :=
  (M.may s ρ x true ∧ w = .wait x ρ) ∨ (M.may s ρ x false ∧ now w)
def lhe (ap : LE A → Prog A → Lz A → Prop) (ρ : LE A) : Prog A → Lz A → Prop
  | .quote d, o => o = d.toLz
  | .var n, o => match ρ.get n with | some l => force ap l o | none => M.say (.var n ρ) o
  | .lam b, o => o = .fn b ρ
  | .app f x, o => ∃ g, lhe ap ρ f g ∧ ∃ w, part M .arg ρ x (lhe ap ρ x) w ∧ lenter M ap g w o
  | .ite c t e, o => ∃ v, lhe ap ρ c v ∧
      ((v = .atom Truth.tt ∧ lhe ap ρ t o) ∨ (v = .atom Truth.ff ∧ lhe ap ρ e o) ∨
       (v ≠ .atom Truth.tt ∧ v ≠ .atom Truth.ff ∧
        ((M.pick v true ∧ lhe ap ρ t o) ∨ (M.pick v false ∧ lhe ap ρ e o) ∨ M.say (.ite v) o)))
  | .un u a, o => ∃ v, lhe ap ρ a v ∧ lun M ap u v o
  | .bin .cons x y, o => ∃ v, part M .fst ρ x (lhe ap ρ x) v ∧ ∃ w, part M .snd ρ y (lhe ap ρ y) w ∧ o = .pair v w
  | .bin .eq x y, o => ∃ v, lhe ap ρ x v ∧ ∃ w, lhe ap ρ y w ∧ leq M v w o
/-- With at most `n` functions entered, or things put off taken up, one inside the other. -/
def LR : Nat → LE A → Prog A → Lz A → Prop
  | 0 => fun _ _ _ => False
  | n+1 => lhe M (LR n)
def Force (n : Nat) (l o : Lz A) : Prop := force (LR M n) l o
/-- `l` can be shown as `v`: worked out, and its parts worked out. Functions are not shown. -/
def Shown : Val A → Lz A → Prop
  | .atom a, l => ∃ n, Force M n l (.atom a)
  | .pair v w, l => ∃ n x y, Force M n l (.pair x y) ∧ Shown v x ∧ Shown w y
  | .fn _ _, _ => False
/-- **What a program gives on a machine.** -/
def LGives (p : Prog A) (v : Val A) : Prop := Shown M v (.wait p .nil)
end

/-! ## More steps do no harm -/
section
variable {M : Machine A} {ap ap' : LE A → Prog A → Lz A → Prop}
theorem force_mono (h : ∀ ρ p o, ap ρ p o → ap' ρ p o) {l o : Lz A} (q : force ap l o) : force ap' l o := by
  cases l <;> first | exact q | exact h _ _ _ q
theorem part_mono {s : Spot} {ρ : LE A} {x : Prog A} {P Q : Lz A → Prop} (h : ∀ o, P o → Q o) {w : Lz A}
    (q : part M s ρ x P w) : part M s ρ x Q w := q.imp id fun k => ⟨k.1, h _ k.2⟩
theorem lhe_mono (h : ∀ ρ p o, ap ρ p o → ap' ρ p o) (ρ : LE A) : ∀ p o, lhe M ap ρ p o → lhe M ap' ρ p o := by
  intro p
  induction p with
  | quote d => exact fun _ q => q
  | lam b => exact fun _ q => q
  | var i =>
    intro o q; simp only [lhe] at q ⊢
    cases hg : ρ.get i <;> rw [hg] at q
    · exact q
    · exact force_mono h q
  | app f x i1 i2 =>
    rintro o ⟨g, h1, w, h2, h3⟩
    refine ⟨g, i1 _ h1, w, part_mono i2 h2, ?_⟩
    cases g <;> first | exact h3 | exact h _ _ _ h3
  | ite c t e i1 i2 i3 =>
    rintro o ⟨v, h1, h2⟩
    refine ⟨v, i1 _ h1, ?_⟩
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, ⟨c, d⟩ | ⟨c, d⟩ | c⟩
    · exact .inl ⟨a, i2 _ b⟩
    · exact .inr (.inl ⟨a, i3 _ b⟩)
    · exact .inr (.inr ⟨a, b, .inl ⟨c, i2 _ d⟩⟩)
    · exact .inr (.inr ⟨a, b, .inr (.inl ⟨c, i3 _ d⟩)⟩)
    · exact .inr (.inr ⟨a, b, .inr (.inr c)⟩)
  | un u a i1 =>
    rintro o ⟨v, h1, h2⟩
    refine ⟨v, i1 _ h1, ?_⟩
    cases u <;> cases v <;> first | exact h2 | exact force_mono h h2
  | bin b x y i1 i2 =>
    intro o q
    cases b with
    | cons => obtain ⟨v, h1, w, h2, h3⟩ := q; exact ⟨v, part_mono i1 h1, w, part_mono i2 h2, h3⟩
    | eq => obtain ⟨v, h1, w, h2, h3⟩ := q; exact ⟨v, i1 _ h1, w, i2 _ h2, h3⟩
theorem LR_step : ∀ n (ρ : LE A) p o, LR M n ρ p o → LR M (n+1) ρ p o
  | 0, _, _, _, h => h.elim
  | n+1, ρ, p, o, h => lhe_mono (LR_step n) ρ p o h
theorem LR_mono {n m : Nat} (h : n ≤ m) {ρ : LE A} {p : Prog A} {o : Lz A} (q : LR M n ρ p o) : LR M m ρ p o := by
  induction h with
  | refl => exact q
  | step _ ih => exact LR_step _ _ _ _ ih
theorem Force_mono {n m : Nat} (h : n ≤ m) {l o : Lz A} (q : Force M n l o) : Force M m l o :=
  force_mono (fun _ _ _ => LR_mono h) q
end

/-! ## When something put off is as good as a value -/
section
variable (M : Machine A)
/-- `l` comes to something, and only to what satisfies `P`. -/
def Comes (P : Lz A → Prop) (l : Lz A) : Prop := (∃ n o, Force M n l o) ∧ ∀ n o, Force M n l o → P o
mutual
/-- `o` is `v`, but for parts not worked out yet. -/
def Is : Val A → Lz A → Prop
  | .atom a, o => o = .atom a
  | .pair v w, o => ∃ x y, o = .pair x y ∧ Comes M (Is v) x ∧ Comes M (Is w) y
  | .fn b σ, o => ∃ ρ, o = .fn b ρ ∧ IsE σ ρ
def IsE : Env A → LE A → Prop
  | .nil, ρ => ρ = .nil
  | .cons v σ, ρ => ∃ l ρ', ρ = .cons l ρ' ∧ Comes M (Is v) l ∧ IsE σ ρ'
end
end
section
variable {M : Machine A}
theorem Is.comes {v : Val A} {o : Lz A} (h : Is M v o) : Comes M (Is M v) o := by
  have : ∀ n o', Force M n o o' ↔ o' = o := by
    intro n o'
    cases v with
    | atom a => simp only [Is] at h; subst h; rfl
    | pair a b => simp only [Is] at h; obtain ⟨x, y, rfl, _⟩ := h; rfl
    | fn b σ => simp only [Is] at h; obtain ⟨ρ, rfl, _⟩ := h; rfl
  exact ⟨⟨0, o, (this _ _).2 rfl⟩, fun n o' q => (this _ _).1 q ▸ h⟩
theorem is_data : ∀ d : Data A, Is M d.toVal d.toLz
  | .atom _ => by simp [Data.toVal, Data.toLz, Is]
  | .pair x y => by
    simp only [Data.toVal, Data.toLz, Is]; exact ⟨_, _, rfl, (is_data x).comes, (is_data y).comes⟩
theorem IsE.get : ∀ {σ : Env A} {ρ : LE A} {i : Nat} {v : Val A}, IsE M σ ρ → σ.get i = .val v →
    ∃ l, ρ.get i = some l ∧ Comes M (Is M v) l
  | .nil, _, i, _, _, e => by cases i <;> simp [Env.get] at e
  | .cons w σ, ρ, 0, v, h, e => by
    simp only [IsE] at h; obtain ⟨l, ρ', rfl, h, _⟩ := h
    simp only [Env.get, Res.val.injEq] at e; subst e; exact ⟨l, rfl, h⟩
  | .cons w σ, ρ, i+1, v, h, e => by
    simp only [IsE] at h; obtain ⟨l, ρ', rfl, _, h⟩ := h
    exact (IsE.get h e : ∃ l', ρ'.get i = some l' ∧ _)

/-- The machine that says nothing where the core is silent. -/
def mute : Host A := ⟨fun _ _ => False, fun _ _ => False⟩

theorem part_ok {s : Spot} {ρ : LE A} {x : Prog A} {v : Val A} (h : Comes M (Is M v) (.wait x ρ)) :
    (∃ n w, part M s ρ x (LR M n ρ x) w) ∧ ∀ n w, part M s ρ x (LR M n ρ x) w → Comes M (Is M v) w := by
  constructor
  · obtain ⟨b, hb⟩ := M.some s ρ x
    obtain ⟨⟨n, o, ho⟩, _⟩ := h
    cases b with
    | true => exact ⟨0, _, .inl ⟨hb, rfl⟩⟩
    | false => exact ⟨n, o, .inr ⟨hb, ho⟩⟩
  · rintro n w (⟨_, rfl⟩ | ⟨_, q⟩)
    · exact h
    · exact (h.2 n w q).comes

/-- **Any program with a value when all is worked out first, meeting no silent case, has
that value and no other on every machine.** -/
theorem same_in_any_order : ∀ (n : Nat) (p : Prog A) (σ : Env A) (v : Val A) (ρ : LE A),
    HE mute n σ p v → IsE M σ ρ → Comes M (Is M v) (.wait p ρ) := by
  intro n
  induction n with
  | zero => intro p σ v ρ h; exact h.elim
  | succ n ih =>
  intro p
  -- it is enough to look at runs that have started
  have start : ∀ {q : Prog A} {ρ : LE A} {P : Lz A → Prop}, (∃ m o, LR M (m+1) ρ q o) →
      (∀ m o, LR M (m+1) ρ q o → P o) → Comes M P (.wait q ρ) := fun ⟨m, o, h⟩ k =>
    ⟨⟨m+1, o, h⟩, fun m o q => by cases m with | zero => exact q.elim | succ m => exact k m o q⟩
  induction p with
  | quote d =>
    rintro σ v ρ rfl hρ
    exact start ⟨0, _, rfl⟩ fun m o q => by cases q; exact is_data d
  | lam b =>
    rintro σ v ρ rfl hρ
    exact start ⟨0, _, rfl⟩ fun m o q => by cases q; simp only [Is]; exact ⟨ρ, rfl, hρ⟩
  | var i =>
    intro σ v ρ h hρ
    simp only [HE, he] at h
    cases hg : σ.get i with
    | err e => rw [hg] at h; exact h.elim
    | val w =>
      rw [hg] at h; subst h
      obtain ⟨l, hl, ⟨m, o, ho⟩, hu⟩ := hρ.get hg
      exact start ⟨m, o, by simp only [LR, lhe, hl]; exact ho⟩ fun m o q => by
        simp only [LR, lhe, hl] at q; exact hu m o q
  | app f x i1 i2 =>
    rintro σ v ρ ⟨g, h1, w, h2, h3⟩ hρ
    cases g with
    | atom _ => exact h3.elim
    | pair _ _ => exact h3.elim
    | fn b τ =>
    obtain ⟨⟨m1, g, e1⟩, u1⟩ := i1 σ _ ρ h1 hρ
    obtain ⟨⟨m2, w', e2⟩, u2⟩ := part_ok (s := .arg) (i2 σ _ ρ h2 hρ)
    have body : ∀ {τ' w'}, IsE M τ τ' → Comes M (Is M w) w' → Comes M (Is M v) (.wait b (.cons w' τ')) :=
      fun a c => ih b _ v _ h3 (by simp only [IsE]; exact ⟨_, _, rfl, c, a⟩)
    refine start ?_ ?_
    · have := u1 _ _ e1; simp only [Is] at this; obtain ⟨τ', rfl, ht⟩ := this
      obtain ⟨⟨m3, o, e3⟩, _⟩ := body ht (u2 _ _ e2)
      let m := m1 + m2 + m3
      exact ⟨m, o, _, LR_mono (m := m+1) (by omega) e1, w',
        part_mono (fun _ => LR_mono (m := m+1) (by omega)) e2, LR_mono (m := m) (by omega) e3⟩
    · rintro m o ⟨g, q1, w'', q2, q3⟩
      have := u1 (m+1) _ q1; simp only [Is] at this; obtain ⟨τ', rfl, ht⟩ := this
      exact (body ht (u2 (m+1) _ q2)).2 m o q3
  | ite c t e i1 i2 i3 =>
    rintro σ v ρ ⟨g, h1, h2⟩ hρ
    obtain ⟨⟨m1, g', e1⟩, u1⟩ := i1 σ _ ρ h1 hρ
    rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨_, _, ⟨c, _⟩ | ⟨c, _⟩ | c⟩
    · obtain ⟨⟨m2, o, e2⟩, u2⟩ := i2 σ _ ρ h2 hρ
      have a := u1 _ _ e1; simp only [Is] at a; subst a
      refine start ⟨m1+m2, o, _, LR_mono (m := m1+m2+1) (by omega) e1,
        .inl ⟨rfl, LR_mono (m := m1+m2+1) (by omega) e2⟩⟩ ?_
      rintro m o ⟨g, q1, q2⟩
      have a := u1 (m+1) _ q1; simp only [Is] at a; subst a
      rcases q2 with ⟨_, q⟩ | ⟨a, _⟩ | ⟨a, _⟩
      · exact u2 (m+1) o q
      · exact absurd (Lz.atom.inj a) Truth.ne
      · exact absurd rfl a
    · obtain ⟨⟨m2, o, e2⟩, u2⟩ := i3 σ _ ρ h2 hρ
      have a := u1 _ _ e1; simp only [Is] at a; subst a
      refine start ⟨m1+m2, o, _, LR_mono (m := m1+m2+1) (by omega) e1,
        .inr (.inl ⟨rfl, LR_mono (m := m1+m2+1) (by omega) e2⟩)⟩ ?_
      rintro m o ⟨g, q1, q2⟩
      have a := u1 (m+1) _ q1; simp only [Is] at a; subst a
      rcases q2 with ⟨a, _⟩ | ⟨_, q⟩ | ⟨_, a, _⟩
      · exact absurd (Lz.atom.inj a).symm Truth.ne
      · exact u2 (m+1) o q
      · exact absurd rfl a
    all_goals exact c.elim
  | un u a i1 =>
    rintro σ v ρ ⟨g, h1, h2⟩ hρ
    obtain ⟨⟨m1, g', e1⟩, u1⟩ := i1 σ _ ρ h1 hρ
    cases g with
    | fn _ _ => cases u <;> exact h2.elim
    | atom a =>
      cases u with
      | car => exact h2.elim
      | cdr => exact h2.elim
      | pairp =>
      cases h2
      have a := u1 _ _ e1; simp only [Is] at a; subst a
      refine start ⟨m1, _, _, LR_step _ _ _ _ e1, rfl⟩ ?_
      rintro m o ⟨g, q1, q2⟩
      have a := u1 (m+1) _ q1; simp only [Is] at a; subst a
      cases q2; simp [truth, Is]
    | pair a b =>
      have a := u1 _ _ e1; simp only [Is] at a; obtain ⟨x, y, rfl, hx, hy⟩ := a
      cases u with
      | pairp =>
        cases h2
        refine start ⟨m1, _, _, LR_step _ _ _ _ e1, rfl⟩ ?_
        rintro m o ⟨g, q1, q2⟩
        have a := u1 (m+1) _ q1; simp only [Is] at a; obtain ⟨x, y, rfl, _⟩ := a
        cases q2; simp [truth, Is]
      | car =>
        cases h2
        obtain ⟨m2, o, e2⟩ := hx.1
        refine start ⟨m1+m2, o, _, LR_mono (m := m1+m2+1) (by omega) e1,
          Force_mono (m := m1+m2) (by omega) e2⟩ ?_
        rintro m o ⟨g, q1, q2⟩
        have a := u1 (m+1) _ q1; simp only [Is] at a; obtain ⟨x, y, rfl, hx, hy⟩ := a
        exact hx.2 m o q2
      | cdr =>
        cases h2
        obtain ⟨m2, o, e2⟩ := hy.1
        refine start ⟨m1+m2, o, _, LR_mono (m := m1+m2+1) (by omega) e1,
          Force_mono (m := m1+m2) (by omega) e2⟩ ?_
        rintro m o ⟨g, q1, q2⟩
        have a := u1 (m+1) _ q1; simp only [Is] at a; obtain ⟨x, y, rfl, hx, hy⟩ := a
        exact hy.2 m o q2
  | bin b x y i1 i2 =>
    rintro σ v ρ ⟨g, h1, w, h2, h3⟩ hρ
    cases b with
    | cons =>
      cases h3
      obtain ⟨⟨m1, g', e1⟩, u1⟩ := part_ok (s := .fst) (i1 σ _ ρ h1 hρ)
      obtain ⟨⟨m2, w', e2⟩, u2⟩ := part_ok (s := .snd) (i2 σ _ ρ h2 hρ)
      refine start ⟨m1+m2, _, _, part_mono (fun _ => LR_mono (m := m1+m2+1) (by omega)) e1, _,
        part_mono (fun _ => LR_mono (m := m1+m2+1) (by omega)) e2, rfl⟩ ?_
      rintro m o ⟨g, q1, w, q2, rfl⟩
      simp only [Is]; exact ⟨_, _, rfl, u1 (m+1) _ q1, u2 (m+1) _ q2⟩
    | eq =>
      cases g with
      | pair _ _ => exact h3.elim
      | fn _ _ => exact h3.elim
      | atom a =>
      cases w with
      | pair _ _ => exact h3.elim
      | fn _ _ => exact h3.elim
      | atom b =>
      cases h3
      obtain ⟨⟨m1, g', e1⟩, u1⟩ := i1 σ _ ρ h1 hρ
      obtain ⟨⟨m2, w', e2⟩, u2⟩ := i2 σ _ ρ h2 hρ
      have k := u1 _ _ e1; simp only [Is] at k; subst k
      have k := u2 _ _ e2; simp only [Is] at k; subst k
      refine start ⟨m1+m2, _, _, LR_mono (m := m1+m2+1) (by omega) e1, _,
        LR_mono (m := m1+m2+1) (by omega) e2, rfl⟩ ?_
      rintro m o ⟨g, q1, w, q2, q3⟩
      have k := u1 (m+1) _ q1; simp only [Is] at k; subst k
      have k := u2 (m+1) _ q2; simp only [Is] at k; subst k
      cases q3; by_cases e : a = b <;> simp [truth, Is, e]

/-! ## The last thing done -/
end
/-- Runs that are among the runs of `M`, and that take an `if` and a call as `M` does. All of
`M`'s own are; `Kamea/Lisp/If.lean` has others. -/
structure Run (A : Type) [DecidableEq A] [Truth A] where
  M : Machine A
  V : Nat → LE A → Prog A → Lz A → Prop
  sub : ∀ {n ρ p o}, V n ρ p o → LR M n ρ p o
  ite : ∀ {n ρ c t e o}, V n ρ (.ite c t e) o → ∃ g, V n ρ c g ∧
    ((g = .atom Truth.tt ∧ V n ρ t o) ∨ (g = .atom Truth.ff ∧ V n ρ e o) ∨
      (g ≠ .atom Truth.tt ∧ g ≠ .atom Truth.ff))
  app : ∀ {n ρ f x o}, V (n+1) ρ (.app f x) o → ∃ g, V (n+1) ρ f g ∧
    ∃ w, part M .arg ρ x (V (n+1) ρ x) w ∧ ∀ b τ, g = .fn b τ → V n (.cons w τ) b o
def Run.all (M : Machine A) : Run A where
  M := M
  V := LR M
  sub := id
  ite := @fun n ρ c t e o q => by
    cases n with
    | zero => exact q.elim
    | succ n =>
      obtain ⟨g, h, q⟩ := q
      exact ⟨g, h, q.imp id fun q => q.imp id fun q => ⟨q.1, q.2.1⟩⟩
  app := fun ⟨g, h, w, hw, q⟩ => ⟨g, h, w, hw, fun b τ e => by subst e; exact q⟩
section
variable {M : Run A}
variable (M) in
/-- `p`, with the variables `σ` or what is as good, comes to `o` within `n`. -/
def LH (n : Nat) (σ : Env A) (p : Prog A) (o : Lz A) : Prop := ∃ m ≤ n, ∃ ρ, IsE M.M σ ρ ∧ M.V m ρ p o
theorem LH.zero {σ : Env A} {p : Prog A} {o : Lz A} (h : LH M 0 σ p o) : False := by
  obtain ⟨m, hm, ρ, _, q⟩ := h
  cases Nat.le_zero.1 hm; exact M.sub q
variable {n N N' : Nat} {σ τ : Env A} {c t e f x b : Prog A} {o : Lz A} {w : Val A}
theorem t_yes (hc : HE mute N σ c (.atom Truth.tt)) (h : LH M n σ (.ite c t e) o) : LH M n σ t o := by
  obtain ⟨m, hm, ρ, hρ, q⟩ := h
  obtain ⟨g, q1, q2⟩ := M.ite q
  have a := (same_in_any_order _ _ _ _ _ hc hρ).2 m _ (M.sub q1); simp only [Is] at a; subst a
  rcases q2 with ⟨_, q⟩ | ⟨a, _⟩ | ⟨a, _⟩
  · exact ⟨m, hm, ρ, hρ, q⟩
  · exact absurd (Lz.atom.inj a) Truth.ne
  · exact absurd rfl a
theorem t_no (hc : HE mute N σ c (.atom Truth.ff)) (h : LH M n σ (.ite c t e) o) : LH M n σ e o := by
  obtain ⟨m, hm, ρ, hρ, q⟩ := h
  obtain ⟨g, q1, q2⟩ := M.ite q
  have a := (same_in_any_order _ _ _ _ _ hc hρ).2 m _ (M.sub q1); simp only [Is] at a; subst a
  rcases q2 with ⟨a, _⟩ | ⟨_, q⟩ | ⟨_, a⟩
  · exact absurd (Lz.atom.inj a).symm Truth.ne
  · exact ⟨m, hm, ρ, hρ, q⟩
  · exact absurd rfl a
theorem t_app (hf : HE mute N σ f (.fn b τ)) (hx : HE mute N' σ x w) (h : LH M (n+1) σ (.app f x) o) :
    LH M n (.cons w τ) b o := by
  obtain ⟨m, hm, ρ, hρ, q⟩ := h
  cases m with
  | zero => exact (M.sub q).elim
  | succ m =>
  obtain ⟨g, q1, w', q2, q3⟩ := M.app q
  have a := (same_in_any_order _ _ _ _ _ hf hρ).2 (m+1) _ (M.sub q1)
  simp only [Is] at a; obtain ⟨τ', rfl, ht⟩ := a
  have hw := (part_ok (s := .arg) (same_in_any_order _ _ _ _ _ hx hρ)).2 (m+1) _ (part_mono (fun _ => M.sub) q2)
  exact ⟨m, by omega, _, by simp only [IsE]; exact ⟨_, _, rfl, hw, ht⟩, q3 _ _ rfl⟩

/-! ## The interpreter, one step at a time -/
variable {k u v : Val A} {d x' y z : Data A}
variable (M) in
def LX (n : Nat) (d : Data A) (u k : Val A) (o : Lz A) : Prop := LH M n (at4 k u d) bodyX o
variable (M) in
/-- Handing `w` to `k`. (What is no function is of no interest here.) -/
def LN (n : Nat) (k w : Val A) (o : Lz A) : Prop :=
  match k with | .fn b τ => LH M n (.cons w τ) b o | _ => True
theorem t_hand (hf : HE mute 1 σ f k) (hx : HE mute 1 σ x w) (h : LH M (n+1) σ (.app f x) o) :
    LN M n k w o := by
  cases k with
  | fn b τ => exact t_app hf hx h
  | _ => trivial
theorem t_onto {s p : Prog A} (hs : ∀ o, he mute (HE mute 1) σ s o ↔ o = selfXV)
    (hp : ∀ o, he mute (HE mute 1) σ p o ↔ o = d.toVal) (hu : ∀ o, he mute (HE mute 1) σ e o ↔ o = u)
    (hk : ∀ o, he mute (HE mute 1) σ c o ↔ o = k) (h : LH M (n+1) σ (onto s p e c) o) : LX M n d u k o := by
  refine t_app (N := 2) (N' := 2) ?_ ((hk _).2 rfl) h
  exact ⟨_, ⟨_, ⟨_, (hs _).2 rfl, _, (hs _).2 rfl, rfl⟩, _, (hp _).2 rfl, rfl⟩, _, (hu _).2 rfl, rfl⟩
theorem t_isX {f g : Form} (h : LH M n (at4 k u (.pair (nm g) x')) (isX f c e) o) :
    LH M n (at4 k u (.pair (nm g) x')) (if g = f then c else e) o := by
  by_cases q : g = f
  · rw [if_pos q]; exact t_yes (N := 1) (by simp [HE, he, at4, Env.get, Data.toVal, nm, unH, binH, truth, q]) h
  · rw [if_neg q]; exact t_no (N := 1) (by simp [HE, he, at4, Env.get, Data.toVal, nm, unH, binH, truth, q]) h
theorem t_isM {m m' : Mk} {p : Prog A} (hp : ∀ o, he mute (HE mute 0) σ p o ↔ o = .pair (mkV m') v)
    (h : LH M n σ (isM p m c e) o) : LH M n σ (if m' = m then c else e) o := by
  by_cases q : m' = m
  · rw [if_pos q]; exact t_yes (N := 1) (by change he mute (HE mute 0) _ _ _; simp [he, hp, unH, binH, mkV, mkD, Data.toVal, truth, q]) h
  · rw [if_neg q]; exact t_no (N := 1) (by change he mute (HE mute 0) _ _ _; simp [he, hp, unH, binH, mkV, mkD, Data.toVal, truth, q]) h
theorem t_isA {a b : A} {p : Prog A} (hp : ∀ o, he mute (HE mute 0) σ p o ↔ o = .pair v (.atom b))
    (h : LH M n σ (isA p a c e) o) : LH M n σ (if b = a then c else e) o := by
  by_cases q : b = a
  · rw [if_pos q]; exact t_yes (N := 1) (by change he mute (HE mute 0) _ _ _; simp [he, hp, unH, binH, Data.toVal, truth, q]) h
  · rw [if_neg q]; exact t_no (N := 1) (by change he mute (HE mute 0) _ _ _; simp [he, hp, unH, binH, Data.toVal, truth, q]) h

macro "to_form" h:ident : tactic => `(tactic|
  (simp only [LX, bodyX] at $h:ident
   repeat (replace $h := t_isX $h; simp only [if_true, reduceCtorEq, if_false] at $h:ident)))
/-- What a small piece gives. -/
macro "see" : tactic => `(tactic|
  simp [HE, he, at4, Env.get, Data.toVal, unH, binH, truth, repV, mkD, mkV, yesD, noD, repD_eq])

theorem l_quote (h : LX M (n+1) (.pair (nm .quote) d) u k o) : LN M n k d.toVal o := by
  to_form h; exact t_hand (by see) (by see) h
theorem l_here (h : LX M (n+1) (.pair (nm .here) x') (.pair v w) k o) : LN M n k v o := by
  to_form h; exact t_hand (by see) (by see) (t_yes (N := 1) (by see) h)
theorem l_out (h : LX M (n+1) (.pair (nm .out) d) (.pair v w) k o) : LX M n d w k o := by
  to_form h; exact t_onto (by look) (by look) (by look) (by look) (t_yes (N := 1) (by see) h)
theorem l_lam (h : LX M (n+1) (.pair (nm .lam) d) u k o) :
    LN M n k (.pair (mkV .fn) (.pair d.toVal u)) o := by
  to_form h; exact t_hand (by see) (by see) h
theorem l_app (h : LX M (n+1) (.pair (nm .app) (.pair x' y)) u k o) :
    LX M n x' u (later cApp k u (.pair (nm .app) (.pair x' y))) o := by
  to_form h; exact t_onto (by look) (by look) (by look) (by look; rfl) h
theorem l_ite (h : LX M (n+1) (.pair (nm .ite) (.pair x' y)) u k o) :
    LX M n x' u (later cIte k u (.pair (nm .ite) (.pair x' y))) o := by
  to_form h; exact t_onto (by look) (by look) (by look) (by look; rfl) h
theorem l_un {q : Un} (h : LX M (n+1) (.pair (nm q.form) d) u k o) :
    LX M n d u (later q.next k u (.pair (nm q.form) d)) o := by
  cases q <;> simp only [Un.form, Un.next] at h ⊢ <;> to_form h <;>
    exact t_onto (by look) (by look) (by look) (by look; rfl) h
theorem l_bin {q : Bin} (h : LX M (n+1) (.pair (nm q.form) (.pair x' y)) u k o) :
    LX M n x' u (later q.next k u (.pair (nm q.form) (.pair x' y))) o := by
  cases q <;> simp only [Bin.form, Bin.next] at h ⊢ <;> to_form h <;>
    exact t_onto (by look) (by look) (by look) (by look; rfl) h
theorem j_app (h : LN M (n+1) (later cApp k u (.pair z (.pair x' y))) v o) :
    LX M n y u (later2 cAppX v k u (.pair z (.pair x' y))) o :=
  t_onto (by look) (by look) (by look) (by look; rfl) h
theorem j_bin {q : Bin} (h : LN M (n+1) (later q.next k u (.pair z (.pair x' y))) v o) :
    LX M n y u (later2 q.nextX v k u (.pair z (.pair x' y))) o := by
  cases q <;> exact t_onto (by look) (by look) (by look) (by look; rfl) h
theorem j_app_fn {b : Prog A} (h : LN M (n+1) (later2 cAppX (repV (.fn b τ)) k u z) w o) :
    LX M n (repX b) (.pair w (repE τ)) k o := by
  replace h := t_isM (m' := .fn) (v := .pair (repX b).toVal (repE τ)) (by look; simp [repV]) h
  rw [if_pos rfl] at h
  exact t_onto (by look) (by look; simp [repV, unH]) (by look; simp [repV, unH, binH]) (by look) h
theorem j_yes (h : LN M (n+1) (later cIte k u (.pair z (.pair x' (.pair y d)))) (repV (.atom Truth.tt)) o) :
    LX M n y u k o := by
  replace h := t_isM (m' := .atom) (v := .atom Truth.tt) (by look; simp [repV]) h
  rw [if_pos rfl] at h
  replace h := t_isA (v := mkV .atom) (b := Truth.tt) (by look; simp [repV]) h
  rw [if_pos rfl] at h; exact t_onto (by look) (by look) (by look) (by look) h
theorem j_no (h : LN M (n+1) (later cIte k u (.pair z (.pair x' (.pair y d)))) (repV (.atom Truth.ff)) o) :
    LX M n d u k o := by
  replace h := t_isM (m' := .atom) (v := .atom Truth.ff) (by look; simp [repV]) h
  rw [if_pos rfl] at h
  replace h := t_isA (v := mkV .atom) (b := Truth.ff) (by look; simp [repV]) h
  rw [if_neg (Truth.ne (A := A)).symm] at h
  replace h := t_isA (v := mkV .atom) (b := Truth.ff) (by look; simp [repV]) h
  rw [if_pos rfl] at h; exact t_onto (by look) (by look) (by look) (by look) h

variable (M) in
/-- A value is handed on. (An error is the end, and nothing more need be known.) -/
def lpass (n : Nat) (k : Val A) (r : Res A) (o : Lz A) : Prop :=
  match r with | .val v => LN M n k (repV v) o | .err _ => True
theorem j_un {q : Un} {a : Val A} (h : LN M (n+1) (later q.next k u z) (repV a) o) :
    lpass M n k (q.on a) o := by
  cases a with
  | atom a =>
    cases q <;> try trivial
    replace h := t_isM (m' := .atom) (v := .atom a) (by look; simp [repV]) h
    simp only [reduceCtorEq, if_false] at h
    exact t_hand (by see) (by see) h
  | pair a b =>
    cases q <;>
    · replace h := t_isM (m' := .pair) (v := .pair (repV a) (repV b)) (by look; simp [repV]) h
      rw [if_pos rfl] at h
      exact t_hand (by see) (by see) h
  | fn b σ =>
    cases q <;> try trivial
    replace h := t_isM (m' := .fn) (v := .pair (repX b).toVal (repE σ)) (by look; simp [repV]) h
    simp only [reduceCtorEq, if_false] at h
    exact t_hand (by see) (by see) h
theorem j_binX {q : Bin} {a b : Val A} (h : LN M (n+1) (later2 q.nextX (repV a) k u z) (repV b) o) :
    lpass M n k (q.on a b) o := by
  cases q with
  | cons => exact t_hand (by see) (by see) h
  | eq =>
    cases a with
    | pair _ _ => trivial
    | fn _ _ => trivial
    | atom a =>
    cases b with
    | pair _ _ => trivial
    | fn _ _ => trivial
    | atom b =>
    replace h := t_isM (m' := .atom) (v := .atom a) (by look; simp [repV]) h
    rw [if_pos rfl] at h
    replace h := t_isM (m' := .atom) (v := .atom b) (by look; simp [repV]) h
    rw [if_pos rfl] at h
    by_cases e : a = b
    · replace h := t_yes (N := 1) (by simp [HE, he, Env.get, unH, binH, truth, repV, e]) h
      subst e
      simp only [Bin.on, lpass, decide_true]
      exact t_hand (by see) (by see) h
    · replace h := t_no (N := 1) (by simp [HE, he, Env.get, unH, binH, truth, repV, e]) h
      simp only [Bin.on, lpass, e, decide_false]
      exact t_hand (by see) (by see) h

/-! ## An endless run stays endless -/
theorem LX.zero (h : LX M 0 d u k o) : False := LH.zero h
theorem l_var : ∀ (i : Nat) (ρ : Env A) (n : Nat), LX M n (repVar i) (repE ρ) k o →
    ∃ m < n, lpass M m k (ρ.get i) o
  | _, _, 0, h => h.zero.elim
  | 0, .nil, n+1, _ => ⟨n, by omega, trivial⟩
  | 0, .cons _ _, n+1, h => ⟨n, by omega, l_here h⟩
  | _+1, .nil, n+1, _ => ⟨n, by omega, trivial⟩
  | i+1, .cons _ ρ, n+1, h => by
    obtain ⟨m, hm, q⟩ := l_var i ρ n (l_out h); exact ⟨m, by omega, q⟩

/-- **If `explicit` comes to anything, in any order, the program has a result in our
language.** Each step of the program is a call that is the last thing done, and such a call
takes a step in any order. -/
theorem order_sound : ∀ (n : Nat) (p : Prog A) (ρ : Env A) (k : Val A) (o : Lz A),
    LX M n (repX p) (repE ρ) k o → ∃ r, Ev ρ p r ∧ ∃ m < n, lpass M m k r o := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p ρ k o h
  cases n with
  | zero => exact h.zero.elim
  | succ n =>
  cases p with
  | quote d => exact ⟨_, .quote, n, by omega, by have := l_quote h; rwa [repD_eq] at this⟩
  | var i => exact ⟨_, .var, l_var i ρ _ h⟩
  | lam b => exact ⟨_, .lam, n, by omega, l_lam h⟩
  | app f x =>
    obtain ⟨r, h1, m, hm, q⟩ := ih n (by omega) f ρ _ o (l_app h)
    cases r with
    | err e => exact ⟨_, .app_e1 h1, m, by omega, trivial⟩
    | val g =>
    cases m with
    | zero => exact (LH.zero q).elim
    | succ m =>
    obtain ⟨r, h2, l, hl, q⟩ := ih m (by omega) x ρ _ o (j_app q)
    cases r with
    | err e => exact ⟨_, .app_e2 h1 h2, l, by omega, trivial⟩
    | val w =>
    cases l with
    | zero => exact (LH.zero q).elim
    | succ l =>
    cases g with
    | fn b σ =>
      obtain ⟨r, h3, j, hj, q⟩ := ih l (by omega) b (.cons w σ) k o (j_app_fn q)
      exact ⟨r, .app h1 h2 h3, j, by omega, q⟩
    | atom a => exact ⟨_, .app_no h1 h2 (by simp), l, by omega, trivial⟩
    | pair a b => exact ⟨_, .app_no h1 h2 (by simp), l, by omega, trivial⟩
  | ite c t e =>
    obtain ⟨r, h1, m, hm, q⟩ := ih n (by omega) c ρ _ o (l_ite h)
    cases r with
    | err e => exact ⟨_, .ite_e h1, m, by omega, trivial⟩
    | val g =>
    cases m with
    | zero => exact (LH.zero q).elim
    | succ m =>
    by_cases a : g = .atom Truth.tt
    · subst a
      obtain ⟨r, h2, l, hl, q⟩ := ih m (by omega) t ρ k o (j_yes q)
      exact ⟨r, .ite_yes h1 h2, l, by omega, q⟩
    by_cases b : g = .atom Truth.ff
    · subst b
      obtain ⟨r, h2, l, hl, q⟩ := ih m (by omega) e ρ k o (j_no q)
      exact ⟨r, .ite_no h1 h2, l, by omega, q⟩
    · exact ⟨_, .ite_bad h1 a b, m, by omega, trivial⟩
  | un u a =>
    obtain ⟨r, h1, m, hm, q⟩ := ih n (by omega) a ρ _ o (l_un h)
    cases r with
    | err e => exact ⟨_, .un_e h1, m, by omega, trivial⟩
    | val g =>
    cases m with
    | zero => exact (LH.zero q).elim
    | succ m => exact ⟨_, .un h1, m, by omega, j_un q⟩
  | bin u a b =>
    obtain ⟨r, h1, m, hm, q⟩ := ih n (by omega) a ρ _ o (l_bin h)
    cases r with
    | err e => exact ⟨_, .bin_e1 h1, m, by omega, trivial⟩
    | val g =>
    cases m with
    | zero => exact (LH.zero q).elim
    | succ m =>
    obtain ⟨r, h2, l, hl, q⟩ := ih m (by omega) b ρ _ o (j_bin q)
    cases r with
    | err e => exact ⟨_, .bin_e2 h1 h2, l, by omega, trivial⟩
    | val w =>
    cases l with
    | zero => exact (LH.zero q).elim
    | succ l => exact ⟨_, .bin h1 h2, l, by omega, j_binX q⟩

theorem l_explicit {p : Prog A} (h : LH M (n+1) .nil (explicit p) o) :
    LX M n (repX p) (.atom Truth.ff) (.fn (.var 0) .nil) o :=
  t_onto (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) h

/-! ## What is shown -/
end
section
variable {M : Machine A}
/-- No function in it. -/
def NoFn : Val A → Prop | .atom _ => True | .pair v w => NoFn v ∧ NoFn w | .fn _ _ => False
theorem noFn_data : ∀ d : Data A, NoFn d.toVal
  | .atom _ => trivial | .pair x y => ⟨noFn_data x, noFn_data y⟩
mutual
theorem noFn_repV : ∀ v : Val A, NoFn (repV v)
  | .atom _ => ⟨trivial, trivial⟩
  | .pair x y => ⟨trivial, noFn_repV x, noFn_repV y⟩
  | .fn _ ρ => ⟨trivial, noFn_data _, noFn_repE ρ⟩
theorem noFn_repE : ∀ ρ : Env A, NoFn (repE ρ)
  | .nil => trivial
  | .cons v ρ => ⟨noFn_repV v, noFn_repE ρ⟩
end
theorem noFn_repR : ∀ r : Res A, NoFn (repR r)
  | .val v => noFn_repV v
  | .err e => by cases e <;> simp [repR, repErr, badV, mkV, NoFn, noFn_repV]
/-- What is as good as `v` can be shown as `v` and as nothing else. -/
theorem shown_iff : ∀ {v : Val A} {l : Lz A}, Comes M (Is M v) l → NoFn v → ∀ {v'}, Shown M v' l ↔ v' = v
  | .atom a, l, ⟨⟨n, o, ho⟩, h⟩, _, v' => by
    have e := h _ _ ho; simp only [Is] at e; subst e
    constructor
    · intro q
      cases v' with
      | atom b => obtain ⟨m, q⟩ := q; have := h _ _ q; simp only [Is, Lz.atom.injEq] at this; rw [this]
      | pair _ _ => obtain ⟨m, x, y, q, _⟩ := q; have := h _ _ q; simp [Is] at this
      | fn _ _ => exact q.elim
    · rintro rfl; exact ⟨n, ho⟩
  | .pair a b, l, ⟨⟨n, o, ho⟩, h⟩, hp, v' => by
    constructor
    · intro q
      cases v' with
      | atom b => obtain ⟨m, q⟩ := q; have := h _ _ q; simp [Is] at this
      | pair c d =>
        obtain ⟨m, x, y, q, q1, q2⟩ := q
        have := h _ _ q; simp only [Is, Lz.pair.injEq] at this
        obtain ⟨x', y', ⟨rfl, rfl⟩, hx, hy⟩ := this
        rw [(shown_iff hx hp.1).1 q1, (shown_iff hy hp.2).1 q2]
      | fn _ _ => exact q.elim
    · rintro rfl
      have e := h _ _ ho; simp only [Is] at e; obtain ⟨x, y, rfl, hx, hy⟩ := e
      exact ⟨n, x, y, ho, (shown_iff hx hp.1).2 rfl, (shown_iff hy hp.2).2 rfl⟩
  | .fn _ _, _, _, hp, _ => hp.elim
theorem Shown.some : ∀ {v : Val A} {l : Lz A}, Shown M v l → ∃ n o, Force M n l o
  | .atom _, _, ⟨n, h⟩ => ⟨n, _, h⟩
  | .pair _ _, _, ⟨n, _, _, h, _⟩ => ⟨n, _, h⟩
  | .fn _ _, _, h => h.elim
end

/-- **On every machine, in every order, `explicit` interprets our language**: it gives
exactly the results of the program there, errors written out, and nothing else. -/
theorem explicit_in_any_order (M : Machine A) (p : Prog A) (v : Val A) :
    LGives M (explicit p) v ↔ ∃ r, Ev .nil p r ∧ v = repR r := by
  have good : ∀ {r}, Ev .nil p r → Comes M (Is M (repR r)) (.wait (explicit p) .nil) := fun {r} hr =>
    let ⟨n, h⟩ := (explicit_anywhere mute p _).2 ⟨r, hr, rfl⟩
    same_in_any_order n _ _ _ _ h (by simp [IsE])
  constructor
  · intro h
    obtain ⟨n, o, ho⟩ := h.some
    obtain ⟨r, hr, _⟩ := order_sound (M := .all M) n p .nil _ o
      (l_explicit ⟨n, by omega, .nil, by simp [IsE], ho⟩)
    exact ⟨r, hr, (shown_iff (good hr) (noFn_repR r)).1 h⟩
  · rintro ⟨r, hr, rfl⟩; exact (shown_iff (good hr) (noFn_repR r)).2 rfl

/-! ## So it settles the order too -/
/-- **`explicit` is right about the machine it runs on.** -/
def LFits (M : Machine A) : Prop :=
  ∀ (p : Prog A) (d : Data A), LGives M p d.toVal ↔ LGives M (explicit p) (repV d.toVal)
theorem explicit_says {M : Machine A} {p : Prog A} {d : Data A} :
    LGives M (explicit p) (repV d.toVal) ↔ Ev .nil p (.val d.toVal) := by
  rw [explicit_in_any_order]
  constructor
  · rintro ⟨r, hr, e⟩
    cases r with
    | val v => rwa [repV_data e] at hr
    | err e' => exact absurd e repV_err
  · exact fun hr => ⟨_, hr, rfl⟩
/-- It is right about a machine exactly when that machine's language is ours. -/
theorem fits_order_iff {M : Machine A} :
    LFits M ↔ ∀ (p : Prog A) (d : Data A), LGives M p d.toVal ↔ Ev .nil p (.val d.toVal) :=
  forall_congr' fun _ => forall_congr' fun _ => by rw [explicit_says]
/-- **Then its language is ours.** -/
theorem explicit_settles_order {M : Machine A} (h : LFits M) (p : Prog A) (d : Data A) :
    LGives M p d.toVal ↔ Ev .nil p (.val d.toVal) := fits_order_iff.1 h p d

/-! ## The machines of `Kamea/Lisp/Explicit.lean` are among these: they put nothing off -/
mutual
def emb : Val A → Lz A | .atom a => .atom a | .pair v w => .pair (emb v) (emb w) | .fn b ρ => .fn b (embE ρ)
def embE : Env A → LE A | .nil => .nil | .cons v ρ => .cons (emb v) (embE ρ)
end
mutual
theorem emb_inj : ∀ {v w : Val A}, emb v = emb w → v = w
  | .atom _, w, h => by cases w <;> simp_all [emb]
  | .pair a b, w, h => by
    cases w with
    | pair c d => simp only [emb, Lz.pair.injEq] at h; rw [emb_inj h.1, emb_inj h.2]
    | _ => simp [emb] at h
  | .fn b ρ, w, h => by
    cases w with
    | fn c σ => simp only [emb, Lz.fn.injEq] at h; rw [h.1, embE_inj h.2]
    | _ => simp [emb] at h
theorem embE_inj : ∀ {ρ σ : Env A}, embE ρ = embE σ → ρ = σ
  | .nil, σ, h => by cases σ <;> simp_all [embE]
  | .cons v ρ, σ, h => by
    cases σ with
    | cons w σ => simp only [embE, LE.cons.injEq] at h; rw [emb_inj h.1, embE_inj h.2]
    | nil => simp [embE] at h
end
def embS : Site A → LSite A
  | .var n ρ => .var n (embE ρ) | .app v w => .app (emb v) (emb w) | .ite v => .ite (emb v)
  | .un o v => .un o (emb v) | .eq v w => .eq (emb v) (emb w)
theorem embS_inj {s t : Site A} (h : embS s = embS t) : s = t := by
  cases s <;> cases t <;> simp only [embS, reduceCtorEq, LSite.var.injEq, LSite.app.injEq, LSite.ite.injEq,
    LSite.un.injEq, LSite.eq.injEq] at h
  · rw [h.1, embE_inj h.2]
  · rw [emb_inj h.1, emb_inj h.2]
  · rw [emb_inj h]
  · rw [h.1, emb_inj h.2]
  · rw [emb_inj h.1, emb_inj h.2]
/-- A machine that puts nothing off. -/
def atOnce (H : Host A) : Machine A where
  say s o := ∃ s' v, H.say s' v ∧ s = embS s' ∧ o = emb v
  pick l b := ∃ v, l = emb v ∧ H.pick v b
  may _ _ _ b := b = false
  some _ _ _ := ⟨false, rfl⟩
theorem embE_get : ∀ (ρ : Env A) (i : Nat), (embE ρ).get i = match ρ.get i with | .val v => some (emb v) | .err _ => none
  | .nil, i => by cases i <;> rfl
  | .cons _ _, 0 => rfl
  | .cons _ ρ, i+1 => embE_get ρ i
theorem emb_data : ∀ d : Data A, emb d.toVal = d.toLz
  | .atom _ => rfl
  | .pair x y => by simp [Data.toVal, Data.toLz, emb, emb_data x, emb_data y]
theorem force_emb {ap : LE A → Prog A → Lz A → Prop} {v : Val A} {o : Lz A} : force ap (emb v) o ↔ o = emb v := by
  cases v <;> rfl
section
variable {H : Host A}
theorem say_emb {s : Site A} {o : Lz A} : (atOnce H).say (embS s) o ↔ ∃ v, H.say s v ∧ o = emb v :=
  ⟨fun ⟨_, v, h, e, q⟩ => ⟨v, embS_inj e ▸ h, q⟩, fun ⟨v, h, q⟩ => ⟨_, v, h, rfl, q⟩⟩
theorem pick_emb {v : Val A} {b : Bool} : (atOnce H).pick (emb v) b ↔ H.pick v b :=
  ⟨fun ⟨_, e, h⟩ => emb_inj e ▸ h, fun h => ⟨_, rfl, h⟩⟩
theorem part_emb {s : Spot} {ρ : LE A} {x : Prog A} {P : Lz A → Prop} {w : Lz A} :
    part (atOnce H) s ρ x P w ↔ P w := by simp [part, atOnce]
/-- Going through what a part gives. -/
theorem through {P : Lz A → Prop} {Q : Val A → Prop} (h : ∀ o, P o ↔ ∃ v, Q v ∧ o = emb v) {R : Lz A → Prop} :
    (∃ g, P g ∧ R g) ↔ ∃ v, Q v ∧ R (emb v) :=
  ⟨fun ⟨g, hg, r⟩ => let ⟨v, hv, e⟩ := (h g).1 hg; ⟨v, hv, e ▸ r⟩, fun ⟨v, hv, r⟩ => ⟨_, (h _).2 ⟨v, hv, rfl⟩, r⟩⟩
theorem atOnce_calc : ∀ n (ρ : Env A) p o, LR (atOnce H) n (embE ρ) p o ↔ ∃ v, HE H n ρ p v ∧ o = emb v := by
  intro n
  induction n with
  | zero => intro ρ p o; simp [LR, HE]
  | succ n ih =>
  intro ρ p
  have say : ∀ {s : Site A} {l : LSite A} {o}, l = embS s → ((atOnce H).say l o ↔ ∃ v, H.say s v ∧ o = emb v) :=
    fun e => e ▸ say_emb
  have pull : ∀ {P : Val A → Prop} {Q : Val A → Val A → Prop} {o : Lz A},
      (∃ v, P v ∧ ∃ w, Q v w ∧ o = emb w) ↔ ∃ w, (∃ v, P v ∧ Q v w) ∧ o = emb w := fun {P Q o} =>
    ⟨fun ⟨v, a, w, b, c⟩ => ⟨w, ⟨v, a, b⟩, c⟩, fun ⟨w, ⟨v, a, b⟩, c⟩ => ⟨v, a, w, b, c⟩⟩
  induction p with
  | quote d => intro o; simp [LR, HE, lhe, he, emb_data]
  | lam b => intro o; simp [LR, HE, lhe, he, emb]
  | var i =>
    intro o; simp only [LR, HE, lhe, he, embE_get]
    cases ρ.get i with
    | val v => simp [force_emb]
    | err e => exact say rfl
  | app f x i1 i2 =>
    intro o; simp only [LR, HE] at i1 i2 ⊢
    simp only [lhe, he, part_emb]
    rw [through i1, ← pull]
    refine exists_congr fun g => and_congr_right fun _ => ?_
    rw [through i2, ← pull]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    cases g with
    | fn b σ => exact ih (.cons w σ) b o
    | atom _ => exact say rfl
    | pair _ _ => exact say rfl
  | ite c t e i1 i2 i3 =>
    intro o; simp only [LR, HE] at i1 i2 i3 ⊢
    simp only [lhe, he]
    rw [through i1, ← pull]
    refine exists_congr fun g => and_congr_right fun _ => ?_
    have tt : (emb g = .atom Truth.tt) ↔ g = .atom Truth.tt := ⟨fun h => emb_inj (h.trans rfl), fun h => h ▸ rfl⟩
    have ff : (emb g = .atom Truth.ff) ↔ g = .atom Truth.ff := ⟨fun h => emb_inj (h.trans rfl), fun h => h ▸ rfl⟩
    have sy : (atOnce H).say (.ite (emb g)) o ↔ _ := say (s := .ite g) rfl
    simp only [ne_eq, tt, ff, i2, i3, pick_emb, sy]
    constructor
    · rintro (⟨a, v, b, c⟩ | ⟨a, v, b, c⟩ | ⟨a, a', ⟨b, v, d, c⟩ | ⟨b, v, d, c⟩ | ⟨v, d, c⟩⟩)
      · exact ⟨v, .inl ⟨a, b⟩, c⟩
      · exact ⟨v, .inr (.inl ⟨a, b⟩), c⟩
      · exact ⟨v, .inr (.inr ⟨a, a', .inl ⟨b, d⟩⟩), c⟩
      · exact ⟨v, .inr (.inr ⟨a, a', .inr (.inl ⟨b, d⟩)⟩), c⟩
      · exact ⟨v, .inr (.inr ⟨a, a', .inr (.inr d)⟩), c⟩
    · rintro ⟨v, ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, a', ⟨b, d⟩ | ⟨b, d⟩ | d⟩, c⟩
      · exact .inl ⟨a, v, b, c⟩
      · exact .inr (.inl ⟨a, v, b, c⟩)
      · exact .inr (.inr ⟨a, a', .inl ⟨b, v, d, c⟩⟩)
      · exact .inr (.inr ⟨a, a', .inr (.inl ⟨b, v, d, c⟩)⟩)
      · exact .inr (.inr ⟨a, a', .inr (.inr ⟨v, d, c⟩)⟩)
  | un u a i1 =>
    intro o; simp only [LR, HE] at i1 ⊢
    simp only [lhe, he]
    rw [through i1, ← pull]
    refine exists_congr fun g => and_congr_right fun _ => ?_
    cases u <;> cases g <;> first
      | exact say rfl
      | simp [emb, lun, unH, force_emb, truth]
  | bin b x y i1 i2 =>
    intro o; simp only [LR, HE] at i1 i2 ⊢
    cases b <;> simp only [lhe, he, part_emb] <;> rw [through i1, ← pull] <;>
      refine exists_congr fun g => and_congr_right fun _ => ?_ <;> rw [through i2, ← pull] <;>
      refine exists_congr fun w => and_congr_right fun _ => ?_
    · simp [binH, emb]
    · cases g <;> cases w <;> first
        | exact say rfl
        | simp [emb, leq, binH, truth]
theorem shown_emb {M : Machine A} : ∀ {d : Data A} {v : Val A}, Shown M d.toVal (emb v) ↔ v = d.toVal
  | .atom a, v => by
    simp only [Data.toVal, Shown, Force, force_emb, exists_const]
    exact ⟨fun h => (emb_inj (v := .atom a) h).symm, fun h => h ▸ rfl⟩
  | .pair x y, v => by
    simp only [Data.toVal, Shown, Force, force_emb, exists_const]
    constructor
    · rintro ⟨a, b, e, ha, hb⟩
      cases v with
      | pair v w =>
        simp only [emb, Lz.pair.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        rw [shown_emb.1 ha, shown_emb.1 hb]
      | _ => simp [emb] at e
    · rintro rfl; exact ⟨_, _, rfl, shown_emb.2 rfl, shown_emb.2 rfl⟩
theorem atOnce_gives {p : Prog A} {d : Data A} : LGives (atOnce H) p d.toVal ↔ Gives H p d.toVal := by
  have key : ∀ n o, Force (atOnce H) n (.wait p .nil) o ↔ ∃ v, HE H n .nil p v ∧ o = emb v :=
    fun n o => atOnce_calc n .nil p o
  cases d with
  | atom a =>
    refine exists_congr fun n => (key n _).trans ⟨?_, fun h => ⟨_, h, rfl⟩⟩
    rintro ⟨v, h, e⟩; rw [← emb_inj (v := .atom a) e] at h; exact h
  | pair x y =>
    constructor
    · rintro ⟨n, a, b, h, ha, hb⟩
      obtain ⟨v, h, e⟩ := (key n _).1 h
      have : v = (Data.pair x y).toVal := (shown_emb (M := atOnce H)).1 ⟨0, a, b, force_emb.2 e, ha, hb⟩
      exact ⟨n, this ▸ h⟩
    · rintro ⟨n, h⟩
      exact ⟨n, _, _, (key n _).2 ⟨_, h, rfl⟩, shown_emb.2 rfl, shown_emb.2 rfl⟩
end
theorem ours_fits_order : LFits (atOnce (ours : Host A)) :=
  fits_order_iff.2 fun p d => atOnce_gives.trans (ours_is p d.toVal)

/-! ## Machines that put things off are found out -/
/-- A program with no value: `car` of an atom. -/
def noValue : Prog A := .un .car (.quote (.atom Truth.tt))
theorem noValue_is (ρ : Env A) : Ev ρ noValue (.err (.notPair (.atom Truth.tt))) := .un .quote
def yes' : Prog A := .quote (.atom Truth.tt)
section
variable {M : Machine A}
theorem found {p : Prog A} {e : Err A} (h : LGives M p (.atom Truth.tt)) (h' : Ev .nil p (.err e)) : ¬ LFits M :=
  fun f => by cases Ev.one ((explicit_settles_order f p (.atom Truth.tt)).1 h) h'
/-- A part that is `yes'`, put off or not, comes to true. -/
theorem yes_part (s : Spot) : ∃ w, part M s .nil yes' (lhe M (LR M 1) .nil yes') w ∧
    force (LR M 1) w (.atom Truth.tt) := by
  obtain ⟨b, hb⟩ := M.some s .nil yes'
  cases b with
  | true => exact ⟨_, .inl ⟨hb, rfl⟩, rfl⟩
  | false => exact ⟨_, .inr ⟨hb, rfl⟩, rfl⟩
theorem late_argument_found (h : M.may .arg .nil noValue true) : ¬ LFits M :=
  found (p := .app (.lam yes') noValue) ⟨2, _, rfl, _, .inl ⟨h, rfl⟩, rfl⟩ (.app_e2 .lam (noValue_is _))
theorem late_first_found (h : M.may .fst .nil noValue true) : ¬ LFits M :=
  let ⟨_, h1, h2⟩ := yes_part (M := M) .snd
  found (p := .un .cdr (.bin .cons noValue yes')) ⟨2, _, ⟨_, .inl ⟨h, rfl⟩, _, h1, rfl⟩, h2⟩
    (.un_e (.bin_e1 (noValue_is _)))
theorem late_second_found (h : M.may .snd .nil noValue true) : ¬ LFits M :=
  let ⟨_, h1, h2⟩ := yes_part (M := M) .fst
  found (p := .un .car (.bin .cons yes' noValue)) ⟨2, _, ⟨_, h1, _, .inl ⟨h, rfl⟩, rfl⟩, h2⟩
    (.un_e (.bin_e2 .quote (noValue_is _)))
end

#print axioms same_in_any_order
#print axioms explicit_in_any_order
#print axioms fits_order_iff
#print axioms ours_fits_order
#print axioms late_argument_found
#print axioms late_first_found
#print axioms late_second_found
end Kamea.Lisp
