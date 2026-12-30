import Kamea.Lisp.Order

/-! # The conditional, settled by the interpreter
`Kamea/Lisp/Order.lean` assumes that `if` takes the first branch on true and the second on false, and
works out only the one it takes. Here a machine may do otherwise (`IfMachine`). On true it may
take either branch, and on false either; and when it takes the first it may also have to work
out the second, and when it takes the second also the first. That is sixteen rules. Ours is
one.

* `if_settled`: if `explicit` is right about the machine it runs on, the rule is ours.
* `explicit_settles_all`: and so the machine's language is ours: the conditional, the order
  and the silent cases, together. `ours_fits_all`: it is right about ours.

How the other fifteen are found out:
* false takes the first branch: `(car (cons #t #t))` is taken for a quotation (`false_first`);
* both take the second: every program is taken for an `eq?`, and no pair is ever the answer
  (`always_second`);
* the second is always worked out: the interpreter calls itself for ever (`both_none`);
* only the first is worked out besides: a function whose body runs for ever, never called, is
  run nonetheless (`first_too`).

Assumed: it is one rule and not a different one each time; on what is neither true nor false
`if` takes a branch, either, or gives nothing, but does not make up an answer. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace Kamea.Lisp
open Names
variable {A : Type} [DecidableEq A] [Truth A] [Names A] [Marks A]

structure IfMachine (A : Type) extends Machine A where
  /-- Is the first branch taken on true? On false? -/
  yes : Bool
  no : Bool
  /-- With the first taken, must the second have a value too? And the first, with the second? -/
  andSecond : Bool
  andFirst : Bool
  quiet : ∀ v o, ¬ say (.ite v) o

section
variable (T : IfMachine A)
def IfMachine.takes (v : Lz A) (b : Bool) : Prop :=
  (v = .atom Truth.tt ∧ b = T.yes) ∨ (v = .atom Truth.ff ∧ b = T.no) ∨
  (v ≠ .atom Truth.tt ∧ v ≠ .atom Truth.ff ∧ T.pick v b)
/-- As `lhe`, but for `if`. -/
def the (ap : LE A → Prog A → Lz A → Prop) (ρ : LE A) : Prog A → Lz A → Prop
  | .quote d, o => o = d.toLz
  | .var n, o => match ρ.get n with | some l => force ap l o | none => T.say (.var n ρ) o
  | .lam b, o => o = .fn b ρ
  | .app f x, o => ∃ g, the ap ρ f g ∧ ∃ w, part T.toMachine .arg ρ x (the ap ρ x) w ∧ lenter T.toMachine ap g w o
  | .ite c t e, o => ∃ v, the ap ρ c v ∧
      ((T.takes v true ∧ the ap ρ t o ∧ (T.andSecond = true → ∃ o', the ap ρ e o')) ∨
       (T.takes v false ∧ the ap ρ e o ∧ (T.andFirst = true → ∃ o', the ap ρ t o')))
  | .un u a, o => ∃ v, the ap ρ a v ∧ lun T.toMachine ap u v o
  | .bin .cons x y, o => ∃ v, part T.toMachine .fst ρ x (the ap ρ x) v ∧
      ∃ w, part T.toMachine .snd ρ y (the ap ρ y) w ∧ o = .pair v w
  | .bin .eq x y, o => ∃ v, the ap ρ x v ∧ ∃ w, the ap ρ y w ∧ leq T.toMachine v w o
def TR : Nat → LE A → Prog A → Lz A → Prop
  | 0 => fun _ _ _ => False
  | n+1 => the T (TR n)
def TForce (n : Nat) (l o : Lz A) : Prop := force (TR T n) l o
def TShown : Val A → Lz A → Prop
  | .atom a, l => ∃ n, TForce T n l (.atom a)
  | .pair v w, l => ∃ n x y, TForce T n l (.pair x y) ∧ TShown v x ∧ TShown w y
  | .fn _ _, _ => False
/-- What a program gives on a machine with its own `if`. -/
def TGives (p : Prog A) (v : Val A) : Prop := TShown T v (.wait p .nil)
/-- `explicit` is right about the machine it runs on. -/
def TFits : Prop := ∀ (p : Prog A) (d : Data A), TGives T p d.toVal ↔ TGives T (explicit p) (repV d.toVal)
end

section
variable {T : IfMachine A} {ap ap' : LE A → Prog A → Lz A → Prop}

/-! ## With the right branches, nothing is given that `Kamea/Lisp/Order.lean` does not give -/
theorem takes_tt {b : Bool} : T.takes (.atom Truth.tt) b ↔ b = T.yes := by
  simp [IfMachine.takes, Truth.ne]
theorem takes_ff {b : Bool} : T.takes (.atom Truth.ff) b ↔ b = T.no := by
  simp [IfMachine.takes, (Truth.ne (A := A)).symm]
theorem takes_right {v : Lz A} {b : Bool} (hy : T.yes = true) (hn : T.no = false) (h : T.takes v b) :
    (v = .atom Truth.tt ∧ b = true) ∨ (v = .atom Truth.ff ∧ b = false) ∨
      (v ≠ .atom Truth.tt ∧ v ≠ .atom Truth.ff ∧ T.pick v b) := by
  simpa only [IfMachine.takes, hy, hn] using h
theorem the_sub (hy : T.yes = true) (hn : T.no = false) (h : ∀ ρ p o, ap ρ p o → ap' ρ p o) (ρ : LE A) :
    ∀ p o, the T ap ρ p o → lhe T.toMachine ap' ρ p o := by
  intro p
  induction p with
  | quote d => exact fun _ q => q
  | lam b => exact fun _ q => q
  | var i =>
    intro o q; simp only [the, lhe] at q ⊢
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
    rcases h2 with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;>
      rcases takes_right hy hn a with ⟨a, k⟩ | ⟨a, k⟩ | ⟨a, a', k⟩
    · exact .inl ⟨a, i2 _ b⟩
    · cases k
    · exact .inr (.inr ⟨a, a', .inl ⟨k, i2 _ b⟩⟩)
    · cases k
    · exact .inr (.inl ⟨a, i3 _ b⟩)
    · exact .inr (.inr ⟨a, a', .inr (.inl ⟨k, i3 _ b⟩)⟩)
  | un u a i1 =>
    rintro o ⟨v, h1, h2⟩
    refine ⟨v, i1 _ h1, ?_⟩
    cases u <;> cases v <;> first | exact h2 | exact force_mono h h2
  | bin b x y i1 i2 =>
    intro o q
    cases b with
    | cons => obtain ⟨v, h1, w, h2, h3⟩ := q; exact ⟨v, part_mono i1 h1, w, part_mono i2 h2, h3⟩
    | eq => obtain ⟨v, h1, w, h2, h3⟩ := q; exact ⟨v, i1 _ h1, w, i2 _ h2, h3⟩
theorem TR_sub (hy : T.yes = true) (hn : T.no = false) : ∀ n (ρ : LE A) p o, TR T n ρ p o → LR T.toMachine n ρ p o
  | 0, _, _, _, h => h.elim
  | n+1, ρ, p, o, h => the_sub hy hn (TR_sub hy hn n) ρ p o h
/-- With our rule, just what `Kamea/Lisp/Order.lean` gives. -/
theorem sub_the (hy : T.yes = true) (hn : T.no = false) (h1 : T.andSecond = false) (h2 : T.andFirst = false)
    (h : ∀ ρ p o, ap ρ p o → ap' ρ p o) (ρ : LE A) : ∀ p o, lhe T.toMachine ap ρ p o → the T ap' ρ p o := by
  intro p
  induction p with
  | quote d => exact fun _ q => q
  | lam b => exact fun _ q => q
  | var i =>
    intro o q; simp only [the, lhe] at q ⊢
    cases hg : ρ.get i <;> rw [hg] at q
    · exact q
    · exact force_mono h q
  | app f x i1 i2 =>
    rintro o ⟨g, h1, w, h2, h3⟩
    refine ⟨g, i1 _ h1, w, part_mono i2 h2, ?_⟩
    cases g <;> first | exact h3 | exact h _ _ _ h3
  | ite c t e i1 i2 i3 =>
    rintro o ⟨v, k1, k2⟩
    refine ⟨v, i1 _ k1, ?_⟩
    simp only [h1, h2, reduceCtorEq, false_implies, and_true, IfMachine.takes, hy, hn]
    rcases k2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, ⟨c, d⟩ | ⟨c, d⟩ | c⟩
    · exact .inl ⟨.inl a, i2 _ b⟩
    · exact .inr ⟨.inr (.inl a), i3 _ b⟩
    · exact .inl ⟨.inr (.inr ⟨a, b, c⟩), i2 _ d⟩
    · exact .inr ⟨.inr (.inr ⟨a, b, c⟩), i3 _ d⟩
    · exact (T.quiet _ _ c).elim
  | un u a i1 =>
    rintro o ⟨v, h1, h2⟩
    refine ⟨v, i1 _ h1, ?_⟩
    cases u <;> cases v <;> first | exact h2 | exact force_mono h h2
  | bin b x y i1 i2 =>
    intro o q
    cases b with
    | cons => obtain ⟨v, h1, w, h2, h3⟩ := q; exact ⟨v, part_mono i1 h1, w, part_mono i2 h2, h3⟩
    | eq => obtain ⟨v, h1, w, h2, h3⟩ := q; exact ⟨v, i1 _ h1, w, i2 _ h2, h3⟩
theorem TR_eq (hy : T.yes = true) (hn : T.no = false) (h1 : T.andSecond = false) (h2 : T.andFirst = false) :
    ∀ n (ρ : LE A) p o, TR T n ρ p o ↔ LR T.toMachine n ρ p o
  | 0, _, _, _ => Iff.rfl
  | n+1, ρ, p, o => ⟨TR_sub hy hn _ _ _ _,
      sub_the hy hn h1 h2 (fun ρ p o => (TR_eq hy hn h1 h2 n ρ p o).2) ρ p o⟩
theorem TShown_eq (hy : T.yes = true) (hn : T.no = false) (h1 : T.andSecond = false) (h2 : T.andFirst = false) :
    ∀ (v : Val A) l, TShown T v l ↔ Shown T.toMachine v l := by
  have f : ∀ n l o, TForce T n l o ↔ Force T.toMachine n l o := fun n l o => by
    cases l <;> first | exact Iff.rfl | exact TR_eq hy hn h1 h2 n _ _ _
  intro v
  induction v using Val.rec (motive_2 := fun _ => True) with
  | atom a => intro l; simp only [TShown, Shown, f]
  | pair v w i1 i2 => intro l; simp only [TShown, Shown, f, i1, i2]
  | fn _ _ => intro l; exact Iff.rfl
  | nil => trivial
  | cons => trivial

/-! ## A call of the interpreter, whatever `if` does -/
def selfL : Lz A := .fn (.lam (.lam (.lam bodyX))) .nil
theorem force_fn {b : Prog A} {ρ : LE A} {j : Nat} {g : Lz A} : TForce T j (.fn b ρ) g ↔ g = .fn b ρ := Iff.rfl
theorem force_data {d : Data A} {g : Lz A} : force ap d.toLz g ↔ g = d.toLz := by cases d <;> rfl
/-- What is passed for `x` comes only to what `x` comes to. -/
theorem part_only {ρ : LE A} {x : Prog A} {v w g : Lz A} {s : Spot} {n j : Nat} (hx : ∀ m g, TR T m ρ x g → g = v)
    (hv : ∀ j g, TForce T j v g → g = v) (h : part T.toMachine s ρ x (TR T n ρ x) w)
    (q : TForce T j w g) : g = v := by
  rcases h with ⟨_, rfl⟩ | ⟨_, h⟩
  · exact hx j g q
  · rw [hx _ _ h] at q; exact hv _ _ q
theorem onto_inv {n : Nat} {ρ : LE A} {s p e c : Prog A} {o : Lz A} (hs : ∀ m g, TR T m ρ s g → g = selfL)
    (h : TR T n ρ (onto s p e c) o) : ∃ m < n, ∃ k u d s', TR T m (.cons k (.cons u (.cons d (.cons s' .nil)))) bodyX o ∧
      part T.toMachine .arg ρ c (TR T n ρ c) k ∧ part T.toMachine .arg ρ p (TR T n ρ p) d ∧
      ∀ j g, TForce T j s' g → g = selfL := by
  cases n with
  | zero => exact h.elim
  | succ n =>
  obtain ⟨g1, ⟨g2, ⟨g3, ⟨g4, h4, s', hs', e1⟩, d, hd, e2⟩, u, hu, e3⟩, k, hk, e4⟩ := h
  cases hs (n+1) _ h4
  cases n with
  | zero => exact e1.elim
  | succ n =>
  cases e1; cases e2; cases e3
  exact ⟨n+1, by omega, k, u, d, s', e4, hk, hd, fun j g q => part_only (n := n+2) hs (fun _ _ q => q) hs' q⟩
theorem var_only {ρ : LE A} {i : Nat} {l v : Lz A} (hl : ρ.get i = some l) (h : ∀ j g, TForce T j l g → g = v) :
    ∀ m g, TR T m ρ (.var i) g → g = v := by
  intro m g q
  cases m with
  | zero => exact q.elim
  | succ m => simp only [TR, the, hl] at q; exact h m g q
/-- `explicit p` begins with a call: the program written out, and giving the answer back. -/
theorem explicit_inv {n : Nat} {p : Prog A} {o : Lz A} (h : TR T n .nil (explicit p) o) :
    ∃ m k u d s', TR T m (.cons k (.cons u (.cons d (.cons s' .nil)))) bodyX o ∧
      (∀ j g, TForce T j k g → g = .fn (.var 0) .nil) ∧ (∀ j g, TForce T j d g → g = (repX p).toLz) ∧
      ∀ j g, TForce T j s' g → g = selfL := by
  have one : ∀ {x : Prog A} {v : Lz A}, (∀ ap : LE A → Prog A → Lz A → Prop, ∀ g, the T ap .nil x g → g = v) →
      ∀ m g, TR T m .nil x g → g = v := fun h m g q => by
    cases m with | zero => exact q.elim | succ m => exact h _ _ q
  have h1 : ∀ m g, TR T m .nil selfX g → g = selfL := one fun _ _ q => q
  have h2 : ∀ m g, TR T m .nil (.lam (.var 0)) g → g = .fn (.var 0) .nil := one fun _ _ q => q
  have h3 : ∀ m g, TR T m .nil (.quote (repX p)) g → g = (repX p).toLz := one fun _ _ q => q
  obtain ⟨m, _, k, u, d, s', h, hk, hd, hs⟩ := onto_inv h1 h
  exact ⟨m, k, u, d, s', h, fun j g => part_only h2 (fun _ _ q => q) hk,
    fun j g => part_only h3 (fun _ _ q => force_data.1 q) hd, hs⟩

/-! ## The second branch always worked out: it calls itself for ever -/
theorem isX_second (h : T.andSecond = true) {ρ : LE A} {f : Form} {c e : Prog A} {o : Lz A}
    (q : the T ap ρ (isX f c e) o) : ∃ o', the T ap ρ e o' := by
  obtain ⟨v, _, ⟨_, _, k⟩ | ⟨_, k, _⟩⟩ := q
  · exact k h
  · exact ⟨_, k⟩
theorem both_none (h : T.andSecond = true) : ∀ (n : Nat) (ρ : LE A) (l o : Lz A), ρ.get 3 = some l →
    (∀ j g, TForce T j l g → g = selfL) → ¬ TR T n ρ bodyX o := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ρ l o hl hs q
  cases n with
  | zero => exact q.elim
  | succ n =>
  have q : ∃ o, the T (TR T n) ρ bodyX o := ⟨o, q⟩
  simp only [bodyX] at q
  iterate 10 replace q := q.elim fun _ q => isX_second h q
  obtain ⟨o, q⟩ := q
  obtain ⟨m, hm, k, u, d, s', q, _, _, hs'⟩ := onto_inv (n := n+1) (var_only hl hs) q
  exact ih m hm _ s' o rfl hs' q

/-! ## False takes the first branch: a program is taken for a quotation -/
theorem test_is {ρ : LE A} {l : Lz A} {d : Data A} {f g : Form} {n : Nat} {v : Lz A} (hl : ρ.get 2 = some l)
    (hd : ∀ j o, TForce T j l o → o = (Data.pair (nm g) d).toLz)
    (h : the T (TR T n) ρ (.bin .eq (.un .car (.var 2)) (.quote (nm f))) v) :
    v = .atom (if g = f then Truth.tt else Truth.ff) := by
  obtain ⟨a, ⟨b, h1, h2⟩, c, h3, h4⟩ := h
  simp only [the, hl] at h1
  cases hd _ _ h1; cases h3; cases h2; cases h4
  simp [nm]
/-- The program whose value is true, whatever `if` does. -/
def carCons : Prog A := .un .car (.bin .cons yes' yes')
theorem gives_carCons : TGives T carCons (.atom Truth.tt) := by
  have one : ∀ s, ∃ w, part T.toMachine s .nil yes' (the T (TR T 1) .nil yes') w ∧
      force (TR T 1) w (.atom Truth.tt) := by
    intro s
    obtain ⟨b, hb⟩ := T.some s .nil yes'
    cases b with
    | true => exact ⟨_, .inl ⟨hb, rfl⟩, rfl⟩
    | false => exact ⟨_, .inr ⟨hb, rfl⟩, rfl⟩
  obtain ⟨w, h1, h2⟩ := one .fst
  obtain ⟨w', h1', _⟩ := one .snd
  exact ⟨2, _, ⟨_, h1, _, h1', rfl⟩, h2⟩
theorem false_first (h : T.no = true) : ¬ TFits T := by
  intro fit
  obtain ⟨n, x, y, q, _, m', q'⟩ := (fit carCons (.atom Truth.tt)).1 gives_carCons
  obtain ⟨m, k, u, d, s', q, hk, hd, _⟩ := explicit_inv q
  cases m with
  | zero => exact q.elim
  | succ m =>
  obtain ⟨v, h1, q⟩ := q
  cases test_is (g := .car) rfl hd h1
  simp only [reduceCtorEq, if_false, takes_ff, h, Bool.false_eq_true, false_and, or_false, true_and] at q
  obtain ⟨⟨g, k1, w, k2, k3⟩, _⟩ := q
  cases hk _ _ k1
  -- what is given back is the program written out, less its first name
  have hr : ∀ i g, TR T i (.cons k (.cons u (.cons d (.cons s' .nil)))) (.un .cdr (.var 2)) g →
      g = (repX (.bin .cons yes' yes' : Prog A)).toLz := by
    intro i g q
    cases i with
    | zero => exact q.elim
    | succ i =>
      obtain ⟨b, q1, q2⟩ := q
      cases hd _ _ q1
      exact (force_data (ap := TR T i) (d := repX (.bin .cons yes' yes'))).1 q2
  cases m with
  | zero => exact k3.elim
  | succ m =>
  have := part_only hr (fun _ _ q => force_data.1 q) (n := m+2) k2 (show TForce T m w _ from k3)
  cases this
  cases q'

/-! ## Both take the second: no pair is ever the answer -/
variable (T) in
/-- An answer that is no pair of the language: whatever marks it, it is not that of a pair. -/
def NoPair (o : Lz A) : Prop := ∀ x y, o = .pair x y → ∀ j z, TForce T j x z → z ≠ .atom (Marks.mark .pair)
variable (T) in
/-- `true`: given anything, this ends in no pair. `false`: this gives back what it is given. -/
def Next : Bool → Nat → Lz A → Prop
  | true, n, l => ∀ j g, TForce T j l g → ∃ b τ, g = .fn b τ ∧ ∀ w i o, i < n → TR T i (.cons w τ) b o → NoPair T o
  | false, _, l => ∀ j g, TForce T j l g → g = .fn (.var 0) .nil
theorem Next.le {b : Bool} {n m : Nat} {l : Lz A} (h : m ≤ n) (q : Next T b n l) : Next T b m l := by
  cases b with
  | false => exact q
  | true => intro j g k; obtain ⟨b, τ, e, r⟩ := q j g k; exact ⟨b, τ, e, fun w i o hi => r w i o (by omega)⟩
/-- How the interpreter's pieces end, where variable `k` is what is next and `s` the
interpreter: by handing on, by a call of the interpreter, or by an error. -/
inductive Ends : Bool → Nat → Nat → Prog A → Prop
  | hand {k s x} : Ends true k s (.app (.var k) x)
  | give {k s a} : Ends false k s (.app (.var k) (.quote (repD (.atom a))))
  | same {k s p e} : Ends true k s (onto (.var s) p e (.var k))
  | call {b k s p e c} : Ends b (k+1) (s+1) c → Ends b k s (onto (.var s) p e (.lam c))
  | bad {b k s m v} : Ends b k s (badP m v)
  | ite {b k s c t e} : Ends b k s t → Ends b k s e → Ends b k s (.ite c t e)
theorem ends_eq (b : Bool) : Ends (A := A) b 1 4 cEq := by
  cases b
  · exact .call (.ite (.ite (.ite .give .give) .bad) .bad)
  · exact .call (.ite (.ite (.ite .hand .hand) .bad) .bad)
theorem ends_body : Ends (A := A) true 0 3 bodyX := by
  refine .ite .hand (.ite (.ite .hand .bad) (.ite (.ite .same .bad) (.ite .hand (.ite (.call ?_) (.ite (.call ?_)
    (.ite (.call ?_) (.ite (.call ?_) (.ite (.call ?_) (.ite (.call ?_) (.call (ends_eq _)))))))))))
  · exact .call (.ite .same .bad)
  · exact .ite (.ite .same (.ite .same .bad)) .bad
  · exact .ite .hand .bad
  · exact .ite .hand .bad
  · exact .ite .hand .hand
  · exact .call .hand
theorem ends_ok : ∀ (n : Nat) {b : Bool} {k s : Nat} {p : Prog A}, Ends b k s p → ∀ {ρ : LE A} {l l' o : Lz A},
    ρ.get k = some l → ρ.get s = some l' → Next T b n l → (∀ j g, TForce T j l' g → g = selfL) →
    TR T n ρ p o → NoPair T o := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro b k s p hp
  cases n with
  | zero => intro _ _ _ _ _ _ _ _ q; exact q.elim
  | succ n =>
  induction hp with
  | hand =>
    intro ρ l l' o hk hs hl _ q
    obtain ⟨g, h1, w, _, h3⟩ := q
    simp only [the, hk] at h1
    obtain ⟨b, τ, rfl, r⟩ := hl _ _ h1
    exact r w n o (by omega) h3
  | @give k s a =>
    intro ρ l l' o hk hs hl _ q
    obtain ⟨g, h1, w, h2, h3⟩ := q
    simp only [the, hk] at h1
    cases hl _ _ h1
    cases n with
    | zero => exact h3.elim
    | succ n =>
    have : ∀ m g, TR T m ρ (.quote (repD (.atom a))) g → g = (repD (.atom a)).toLz := fun m g q => by
      cases m with | zero => exact q.elim | succ m => exact q
    cases part_only this (fun _ _ q => force_data.1 q) (n := n+2) h2 (show TForce T n w _ from h3)
    intro x y e j z q; cases e; cases q; simp [mkD, Data.toLz]
  | @same k s p e =>
    intro ρ l l' o hk hs hl hl' q
    obtain ⟨m, hm, k', u, d, s', q, h1, _, h3⟩ := onto_inv (n := n+1) (var_only hs hl') q
    refine ih m hm ends_body rfl rfl ?_ h3 q
    have hv : ∀ j g, TR T j ρ (.var k) g → ∃ i, TForce T i l g := fun j g q => by
      cases j with
      | zero => exact q.elim
      | succ j => simp only [TR, the, hk] at q; exact ⟨j, q⟩
    intro j g q
    have : ∃ i, TForce T i l g := by
      rcases h1 with ⟨_, rfl⟩ | ⟨_, h⟩
      · exact hv _ _ q
      · obtain ⟨i, h⟩ := hv _ _ h
        obtain ⟨b, τ, rfl, _⟩ := hl _ _ h
        cases q; exact ⟨i, h⟩
    obtain ⟨i, h⟩ := this
    exact Next.le (b := true) (by omega) hl i g h
  | @call b k s p e c hc _ =>
    intro ρ l l' o hk hs hl hl' q
    obtain ⟨m, hm, k', u, d, s', q, h1, _, h3⟩ := onto_inv (n := n+1) (var_only hs hl') q
    refine ih m hm ends_body rfl rfl ?_ h3 q
    intro j g q
    have : g = .fn c ρ := part_only (fun m g q => by
      cases m with | zero => exact q.elim | succ m => exact q) (fun _ _ q => q) h1 q
    refine ⟨c, ρ, this, fun w i o hi r => ?_⟩
    exact ih i (by omega) hc (ρ := .cons w ρ) hk hs (hl.le (by omega)) hl' r
  | bad =>
    intro ρ l l' o _ _ _ _ q
    obtain ⟨x, h1, y, _, rfl⟩ := q
    intro x' y' e j z q; cases e
    have := part_only (n := n+1) (v := .atom (Marks.mark .err)) (fun m g q => by
      cases m with | zero => exact q.elim | succ m => exact q) (fun _ _ q => q) h1 q
    rw [this]; simp
  | ite _ _ i1 i2 =>
    intro ρ l l' o hk hs hl hl' q
    obtain ⟨v, _, ⟨_, q, _⟩ | ⟨_, q, _⟩⟩ := q
    · exact i1 hk hs hl hl' q
    · exact i2 hk hs hl hl' q
theorem always_second (hy : T.yes = false) (hn : T.no = false) : ¬ TFits T := by
  intro fit
  let dd : Data A := .pair (.atom Truth.tt) (.atom Truth.tt)
  have g : TGives T (.quote dd) dd.toVal := ⟨1, _, _, rfl, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  obtain ⟨n, x, y, q, ⟨j, q'⟩, _⟩ := (fit _ _).1 g
  obtain ⟨m, k, u, d, s', q, hk, hd, hs⟩ := explicit_inv q
  cases m with
  | zero => exact q.elim
  | succ m =>
  have skip : ∀ {f c e o}, the T (TR T m) (.cons k (.cons u (.cons d (.cons s' .nil)))) (isX f c e) o →
      the T (TR T m) (.cons k (.cons u (.cons d (.cons s' .nil)))) e o := by
    intro f c e o q
    obtain ⟨v, h1, q⟩ := q
    cases test_is (g := .quote) rfl hd h1
    rcases q with ⟨a, _⟩ | ⟨_, q, _⟩
    · split at a
      · have := takes_tt.1 a; rw [hy] at this; cases this
      · have := takes_ff.1 a; rw [hn] at this; cases this
    · exact q
  simp only [TR, bodyX] at q
  iterate 10 replace q := skip q
  exact ends_ok (m+1) (b := false) (k := 0) (s := 3) (.call (ends_eq false)) rfl rfl hk hs q x y rfl j _ q' rfl

/-! ## The first worked out besides: a body that runs for ever is run, though never called -/
/-- The runs of a machine that takes the right branches. -/
def Run.ofIf (T : IfMachine A) (hy : T.yes = true) (hn : T.no = false) : Run A where
  M := T.toMachine
  V := TR T
  sub := TR_sub hy hn _ _ _ _
  ite := @fun n ρ c t e o q => by
    cases n with
    | zero => exact q.elim
    | succ n =>
    obtain ⟨g, h, ⟨a, b, _⟩ | ⟨a, b, _⟩⟩ := q <;> refine ⟨g, h, ?_⟩ <;>
      rcases takes_right hy hn a with ⟨a, k⟩ | ⟨a, k⟩ | ⟨a, a', _⟩ <;>
      first | exact .inr (.inr ⟨a, a'⟩) | exact .inl ⟨a, b⟩ | exact .inr (.inl ⟨a, b⟩) | cases k
  app := fun ⟨g, h, w, hw, q⟩ => ⟨g, h, w, hw, fun b τ e => by subst e; exact q⟩
def twice : Prog A := .app (.var 0) (.var 0)
/-- Runs for ever. -/
def loop : Prog A := .app (.lam twice) (.lam twice)
theorem loop_none (r : Res A) : ¬ Ev .nil (loop : Prog A) r := by
  have h : ∀ n, calc' n (.cons (.fn twice .nil) .nil) (twice : Prog A) = none := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [twice, calc', ev1, Env.get, andThen, enter] at ih ⊢; exact ih
  intro e
  obtain ⟨n, q⟩ := e.calc
  cases n with
  | zero => cases q
  | succ n =>
    have : calc' (n+1) .nil (loop : Prog A) = none := by
      simp only [loop, calc', ev1, andThen, enter]; exact h n
    rw [this] at q; cases q
/-- `loop` stands in a function that is passed and never called. -/
def unused : Prog A := .app (.lam (.app (.lam yes') (.lam loop))) yes'
theorem gives_unused : TGives T unused (.atom Truth.tt) := by
  have any : ∀ {ap : LE A → Prog A → Lz A → Prop} {ρ : LE A} {x : Prog A} {v : Lz A}, the T ap ρ x v →
      ∃ w, part T.toMachine .arg ρ x (the T ap ρ x) w := by
    intro ap ρ x v hv
    obtain ⟨b, hb⟩ := T.some .arg ρ x
    cases b with
    | true => exact ⟨_, .inl ⟨hb, rfl⟩⟩
    | false => exact ⟨_, .inr ⟨hb, hv⟩⟩
  obtain ⟨w, hw⟩ := any (ap := TR T 2) (ρ := .nil) (x := yes') rfl
  obtain ⟨w', hw'⟩ := any (ap := TR T 1) (ρ := .cons w .nil) (x := .lam loop) rfl
  exact ⟨3, _, rfl, w, hw, _, rfl, w', hw', rfl⟩
theorem t_besides (hy : T.yes = true) (hn : T.no = false) (h2 : T.andFirst = true) {n N : Nat} {σ : Env A}
    {c t e : Prog A} {o : Lz A} (hc : HE mute N σ c (.atom Truth.ff))
    (h : LH (Run.ofIf T hy hn) n σ (.ite c t e) o) : ∃ o', LH (Run.ofIf T hy hn) n σ t o' := by
  obtain ⟨m, hm, ρ, hρ, q⟩ := h
  cases m with
  | zero => exact q.elim
  | succ m =>
  obtain ⟨g, q1, q2⟩ := q
  have a := (same_in_any_order _ _ _ _ _ hc hρ).2 (m+1) _ (TR_sub hy hn _ _ _ _ q1)
  simp only [Is] at a; subst a
  rcases q2 with ⟨a, _⟩ | ⟨_, _, q⟩
  · have := takes_ff.1 a; rw [hn] at this; cases this
  · obtain ⟨o', q⟩ := q h2; exact ⟨o', m+1, hm, ρ, hρ, q⟩
theorem first_too (hy : T.yes = true) (hn : T.no = false) (h2 : T.andFirst = true) : ¬ TFits T := by
  intro fit
  obtain ⟨n, x, y, q, _⟩ := (fit unused (.atom Truth.tt)).1 gives_unused
  let R := Run.ofIf T hy hn
  have q : LH R (n+1) .nil (explicit unused) _ := ⟨n, by omega, .nil, by simp [IsE], q⟩
  -- on to the function that is passed, with one variable in hand
  have q := l_explicit q
  cases n with | zero => exact q.zero | succ n =>
  have q := l_app q
  cases n with | zero => exact q.zero | succ n =>
  have q := l_lam q
  cases n with | zero => exact LH.zero q | succ n =>
  have q := j_app q
  cases n with | zero => exact q.zero | succ n =>
  have q := l_quote q
  cases n with | zero => exact LH.zero q | succ n =>
  have q := j_app_fn (τ := .nil) (b := .app (.lam yes') (.lam loop)) q
  cases n with | zero => exact q.zero | succ n =>
  have q := l_app q
  cases n with | zero => exact q.zero | succ n =>
  have q := l_lam q
  cases n with | zero => exact LH.zero q | succ n =>
  have q := j_app q
  cases n with | zero => exact q.zero | succ n =>
  -- it is no variable; but the branch for variables is worked out besides
  simp only [LX, bodyX] at q
  replace q := t_isX q; simp only [reduceCtorEq, if_false] at q
  replace q := t_isX q; simp only [reduceCtorEq, if_false] at q
  obtain ⟨o', q⟩ := t_besides hy hn h2 (N := 1)
    (by simp [HE, he, at4, Env.get, Data.toVal, nm, unH, binH, truth]) q
  have q := t_onto (d := repX loop) (u := repE .nil) (by look) (by look) (by look) (fun _ => Iff.rfl)
    (t_yes (N := 1) (by see) q)
  obtain ⟨r, hr, _⟩ := order_sound n loop .nil _ o' q
  exact loop_none r hr

/-! ## So it settles the conditional -/
/-- **If `explicit` is right about the machine it runs on, the rule of `if` is ours.** -/
theorem if_settled (fit : TFits T) :
    T.yes = true ∧ T.no = false ∧ T.andSecond = false ∧ T.andFirst = false := by
  have hn : T.no = false := Bool.eq_false_iff.2 fun h => false_first h fit
  have hy : T.yes = true := by
    cases h : T.yes with
    | true => rfl
    | false => exact (always_second h hn fit).elim
  refine ⟨hy, hn, Bool.eq_false_iff.2 fun h => ?_, Bool.eq_false_iff.2 fun h => first_too hy hn h fit⟩
  obtain ⟨n, x, y, q, _⟩ := (fit unused (.atom Truth.tt)).1 gives_unused
  obtain ⟨m, k, u, d, s', q, _, _, hs⟩ := explicit_inv q
  exact both_none h m _ s' _ rfl hs q
theorem fits_with_ours (hy : T.yes = true) (hn : T.no = false) (h1 : T.andSecond = false)
    (h2 : T.andFirst = false) : TFits T ↔ LFits T.toMachine :=
  forall_congr' fun _ => forall_congr' fun _ => by
    simp only [TGives, LGives, TShown_eq hy hn h1 h2]
/-- **And the machine's language is ours**: the conditional, the order and the silent cases. -/
theorem explicit_settles_all (fit : TFits T) (p : Prog A) (d : Data A) :
    TGives T p d.toVal ↔ Ev .nil p (.val d.toVal) := by
  obtain ⟨hy, hn, h1, h2⟩ := if_settled fit
  rw [TGives, TShown_eq hy hn h1 h2]
  exact explicit_settles_order ((fits_with_ours hy hn h1 h2).1 fit) p d
end
/-- Ours. -/
def oursAll : IfMachine A where
  toMachine := atOnce ours
  yes := true
  no := false
  andSecond := false
  andFirst := false
  quiet := by
    rintro v o ⟨s, w, h, e, _⟩
    cases s <;> simp [embS] at e
    exact h
theorem ours_fits_all : TFits (oursAll : IfMachine A) :=
  (fits_with_ours rfl rfl rfl rfl).2 ours_fits_order

#print axioms false_first
#print axioms always_second
#print axioms both_none
#print axioms first_too
#print axioms if_settled
#print axioms explicit_settles_all
#print axioms ours_fits_all
end Kamea.Lisp
