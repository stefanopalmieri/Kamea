import Kamea.Small.Values

/-! # What reading itself costs
A program that reads programs, asked about its own text, can be made to disagree with itself. The
argument is Cantor's and Turing's, and holds for nearly any language; here it is for this one.

A program here has one input, and gives no answer when it goes wrong or runs for ever.

* `price`: whatever reads a set of programs, the program that asks it about itself and says
  otherwise gives no answer, if it is in the set. `all_answer`: so where every program answers, no
  reader, unless the set lacks that one program. `without_functions`: an example.
* `reader_reads`, `turned_endless`: the interpreter is such a reader, and for it that program does not
  go wrong: it runs for ever. `endless_goes_on` says why the word is right.
* `no_deciding`: no program says of every program and input whether an answer comes.
* `missing`: a definite rule for answers, one for each data, that no program follows. -/
set_option linter.unusedVariables false
namespace Kamea.Small.Price
open Kamea.Small Kamea.Small.Values Kamea.Closed.Small

/-! ## Going wrong -/
/-- Going wrong before anything is entered but what `aw` covers: an unbound variable, a call of what
is not a function, a `split` of a function, or a part that goes wrong. Parts are taken in no
order, so what is not wrong here is not wrong in any order. -/
def wr (aw : Env → Prog → Prop) : Env → Prog → Prop
  | ρ, .var n => ρ.get n = none
  | _, .lam _ => False
  | _, .nil => False
  | ρ, .app f x => wr aw ρ f ∨ wr aw ρ x ∨ (∃ v, Ev ρ f v ∧ ∀ b σ, v ≠ .fn b σ) ∨
      ∃ b σ w, Ev ρ f (.fn b σ) ∧ Ev ρ x w ∧ aw (.cons w σ) b
  | ρ, .cons a b => wr aw ρ a ∨ wr aw ρ b
  | ρ, .split c n p => wr aw ρ c ∨ (∃ b σ, Ev ρ c (.fn b σ)) ∨ (Ev ρ c .nil ∧ wr aw ρ n) ∨
      ∃ x y, Ev ρ c (.pair x y) ∧ wr aw (.cons y (.cons x ρ)) p
/-- Going wrong with fewer than `n` calls entered on the way there. -/
def W : Nat → Env → Prog → Prop | 0 => fun _ _ => False | n+1 => wr (W n)
def Wrong (ρ : Env) (p : Prog) : Prop := ∃ n, W n ρ p
theorem wr_mono {aw aw' : Env → Prog → Prop} (h : ∀ ρ p, aw ρ p → aw' ρ p) : ∀ p ρ, wr aw ρ p → wr aw' ρ p := by
  intro p
  induction p with
  | var => exact fun _ q => q
  | lam => exact fun _ q => q
  | nil => exact fun _ q => q
  | app f x i j =>
    rintro ρ (q | q | q | ⟨b, σ, w, q, r, t⟩)
    exacts [.inl (i _ q), .inr (.inl (j _ q)), .inr (.inr (.inl q)), .inr (.inr (.inr ⟨b, σ, w, q, r, h _ _ t⟩))]
  | cons a b i j => rintro ρ (q | q); exacts [.inl (i _ q), .inr (j _ q)]
  | split c n p i j k =>
    rintro ρ (q | q | ⟨q, r⟩ | ⟨x, y, q, r⟩)
    exacts [.inl (i _ q), .inr (.inl q), .inr (.inr (.inl ⟨q, j _ r⟩)), .inr (.inr (.inr ⟨x, y, q, k _ r⟩))]
theorem W_step : ∀ n ρ p, W n ρ p → W (n+1) ρ p
  | 0, _, _, h => h.elim | n+1, ρ, p, h => wr_mono (W_step n) p ρ h
theorem W_mono {n m : Nat} (h : n ≤ m) {ρ p} (q : W n ρ p) : W m ρ p := by
  induction h with | refl => exact q | step _ i => exact W_step _ _ _ i

/-- No answer, and nothing wrong either. -/
def Endless (ρ : Env) (p : Prog) : Prop := (¬ ∃ r, Ev ρ p r) ∧ ¬ Wrong ρ p
/-- `p` waits on a call it enters: `q`, with the variables `τ`. -/
inductive Enters : Env → Prog → Env → Prog → Prop
  | here {ρ f x b σ w} : Ev ρ f (.fn b σ) → Ev ρ x w → Enters ρ (.app f x) (.cons w σ) b
  | fst {ρ f x τ q} : Enters ρ f τ q → Enters ρ (.app f x) τ q
  | arg {ρ f x τ q} : Enters ρ x τ q → Enters ρ (.app f x) τ q
  | left {ρ a b τ q} : Enters ρ a τ q → Enters ρ (.cons a b) τ q
  | right {ρ a b τ q} : Enters ρ b τ q → Enters ρ (.cons a b) τ q
  | test {ρ c n p τ q} : Enters ρ c τ q → Enters ρ (.split c n p) τ q
  | none {ρ c n p τ q} : Ev ρ c .nil → Enters ρ n τ q → Enters ρ (.split c n p) τ q
  | some {ρ c n p x y τ q} : Ev ρ c (.pair x y) → Enters (.cons y (.cons x ρ)) p τ q → Enters ρ (.split c n p) τ q
/-- **Endless is the right word**: such a program waits on a call that is such again, and so on
without end. -/
theorem endless_goes_on : ∀ {p : Prog} {ρ : Env}, Endless ρ p → ∃ τ q, Enters ρ p τ q ∧ Endless τ q := by
  have wr1 : ∀ {ρ p n}, wr (W n) ρ p → Wrong ρ p := fun {ρ p n} h => ⟨n+1, h⟩
  intro p
  induction p with
  | var n =>
    rintro ρ ⟨a, b⟩
    cases e : ρ.get n with
    | none => exact (b (wr1 (n := 0) e)).elim
    | some v => exact (a ⟨v, .var e⟩).elim
  | lam => exact fun h => (h.1 ⟨_, .lam⟩).elim
  | nil => exact fun h => (h.1 ⟨_, .nil⟩).elim
  | app f x i j =>
    rintro ρ ⟨a, b⟩
    have bf : ¬ Wrong ρ f := fun ⟨n, h⟩ => b (wr1 (n := n) (.inl (W_step _ _ _ h)))
    have bx : ¬ Wrong ρ x := fun ⟨n, h⟩ => b (wr1 (n := n) (.inr (.inl (W_step _ _ _ h))))
    by_cases hf : ∃ r, Ev ρ f r
    · by_cases hx : ∃ r, Ev ρ x r
      · obtain ⟨v, hf⟩ := hf; obtain ⟨w, hx⟩ := hx
        by_cases g : ∃ c σ, v = .fn c σ
        · obtain ⟨c, σ, rfl⟩ := g
          exact ⟨_, _, .here hf hx, fun ⟨r, h⟩ => a ⟨r, .app hf hx h⟩,
            fun ⟨n, h⟩ => b (wr1 (n := n) (.inr (.inr (.inr ⟨_, _, _, hf, hx, h⟩))))⟩
        · exact (b (wr1 (n := 0) (.inr (.inr (.inl ⟨v, hf, fun c σ e => g ⟨c, σ, e⟩⟩))))).elim
      · obtain ⟨τ, q, e, h⟩ := j ⟨hx, bx⟩; exact ⟨τ, q, .arg e, h⟩
    · obtain ⟨τ, q, e, h⟩ := i ⟨hf, bf⟩; exact ⟨τ, q, .fst e, h⟩
  | cons c d i j =>
    rintro ρ ⟨a, b⟩
    by_cases hc : ∃ r, Ev ρ c r
    · by_cases hd : ∃ r, Ev ρ d r
      · obtain ⟨v, hc⟩ := hc; obtain ⟨w, hd⟩ := hd; exact (a ⟨_, .cons hc hd⟩).elim
      · obtain ⟨τ, q, e, h⟩ := j ⟨hd, fun ⟨n, h⟩ => b (wr1 (n := n) (.inr (W_step _ _ _ h)))⟩; exact ⟨τ, q, .right e, h⟩
    · obtain ⟨τ, q, e, h⟩ := i ⟨hc, fun ⟨n, h⟩ => b (wr1 (n := n) (.inl (W_step _ _ _ h)))⟩; exact ⟨τ, q, .left e, h⟩
  | split c n p i j k =>
    rintro ρ ⟨a, b⟩
    by_cases hc : ∃ r, Ev ρ c r
    · obtain ⟨v, hc⟩ := hc
      cases v with
      | nil =>
        obtain ⟨τ, q, e, h⟩ := j ⟨fun ⟨r, h⟩ => a ⟨r, .none hc h⟩,
          fun ⟨m, h⟩ => b (wr1 (n := m) (.inr (.inr (.inl ⟨hc, W_step _ _ _ h⟩))))⟩
        exact ⟨τ, q, .none hc e, h⟩
      | pair x y =>
        obtain ⟨τ, q, e, h⟩ := k ⟨fun ⟨r, h⟩ => a ⟨r, .some hc h⟩,
          fun ⟨m, h⟩ => b (wr1 (n := m) (.inr (.inr (.inr ⟨x, y, hc, W_step _ _ _ h⟩))))⟩
        exact ⟨τ, q, .some hc e, h⟩
      | fn f σ => exact (b (wr1 (n := 0) (.inr (.inl ⟨f, σ, hc⟩)))).elim
    · obtain ⟨τ, q, e, h⟩ := i ⟨hc, fun ⟨n, h⟩ => b (wr1 (n := n) (.inl (W_step _ _ _ h)))⟩; exact ⟨τ, q, .test e, h⟩

/-! ## What else is in scope -/
mutual
/-- The same but for variables that are kept and never named. -/
inductive V0 : Val → Val → Prop
  | nil : V0 .nil .nil
  | pair {x y x' y'} : V0 x x' → V0 y y' → V0 (.pair x y) (.pair x' y')
  | fn {k b ρ ρ'} : E0 k ρ ρ' → closedAt (k+1) b → V0 (.fn b ρ) (.fn b ρ')
inductive E0 : Nat → Env → Env → Prop
  | zero {ρ ρ'} : E0 0 ρ ρ'
  | cons {k v w ρ ρ'} : V0 v w → E0 k ρ ρ' → E0 (k+1) (.cons v ρ) (.cons w ρ')
end
theorem V0.data : ∀ d : Data, V0 d.toVal d.toVal | .nil => .nil | .pair x y => .pair (data x) (data y)
theorem V0.data_l : ∀ {d : Data} {w}, V0 d.toVal w → w = d.toVal
  | .nil, _, .nil => rfl | .pair _ _, _, .pair a b => by rw [V0.data_l a, V0.data_l b]; rfl
theorem E0.get : ∀ {k ρ ρ'} (i : Nat), E0 k ρ ρ' → i < k → ∃ v w, ρ.get i = some v ∧ ρ'.get i = some w ∧ V0 v w
  | _, _, _, 0, .cons a _, _ => ⟨_, _, rfl, rfl, a⟩
  | _, _, _, i+1, .cons _ b, h => E0.get i b (Nat.lt_of_succ_lt_succ h)
theorem V0.go {ρ p r} (h : Ev ρ p r) : ∀ {k ρ'}, closedAt k p → E0 k ρ ρ' → ∃ r', Ev ρ' p r' ∧ V0 r r' := by
  induction h with
  | @var ρ i v e => intro k ρ' c q; obtain ⟨v', w, a, b, s⟩ := q.get i c; cases e.symm.trans a; exact ⟨w, .var b, s⟩
  | lam => exact fun c q => ⟨_, .lam, .fn q c⟩
  | nil => exact fun _ _ => ⟨_, .nil, .nil⟩
  | app _ _ _ i1 i2 i3 =>
    intro k ρ' c q
    obtain ⟨g, a, s⟩ := i1 c.1 q; obtain ⟨w, b, t⟩ := i2 c.2 q
    cases s with | fn m d => obtain ⟨r', e, z⟩ := i3 d (.cons t m); exact ⟨r', .app a b e, z⟩
  | cons _ _ i1 i2 =>
    intro k ρ' c q; obtain ⟨x, a, s⟩ := i1 c.1 q; obtain ⟨y, b, t⟩ := i2 c.2 q; exact ⟨_, .cons a b, .pair s t⟩
  | none _ _ i1 i2 =>
    intro k ρ' c q; obtain ⟨x, a, s⟩ := i1 c.1 q; obtain ⟨y, b, t⟩ := i2 c.2.1 q; cases s; exact ⟨y, .none a b, t⟩
  | some _ _ i1 i2 =>
    intro k ρ' c q; obtain ⟨x, a, s⟩ := i1 c.1 q
    cases s with | pair s s' => obtain ⟨y, b, t⟩ := i2 c.2.2 (.cons s' (.cons s q)); exact ⟨y, .some a b, t⟩
theorem W_same : ∀ n p {k ρ ρ'}, closedAt k p → E0 k ρ ρ' → W n ρ p → W n ρ' p := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ _ h => h
  | succ n ih =>
    intro p
    induction p with
    | var i => intro k ρ ρ' c q h; obtain ⟨v, w, a, _⟩ := q.get i c; cases h.symm.trans a
    | lam => exact fun _ _ h => h
    | nil => exact fun _ _ h => h
    | app f x i j =>
      rintro k ρ ρ' c q (h | h | ⟨v, h, g⟩ | ⟨b, σ, w, h, h', h''⟩)
      · exact .inl (i c.1 q h)
      · exact .inr (.inl (j c.2 q h))
      · obtain ⟨v', a, s⟩ := V0.go h c.1 q
        exact .inr (.inr (.inl ⟨v', a, fun b σ e => by subst e; cases s; exact g _ _ rfl⟩))
      · obtain ⟨g, a, s⟩ := V0.go h c.1 q; obtain ⟨w', a', t⟩ := V0.go h' c.2 q
        cases s with | fn m d => exact .inr (.inr (.inr ⟨_, _, _, a, a', ih _ d (.cons t m) h''⟩))
    | cons a b i j => rintro k ρ ρ' c q (h | h); exacts [.inl (i c.1 q h), .inr (j c.2 q h)]
    | split t n p i j l =>
      rintro k ρ ρ' c q (h | ⟨b, σ, h⟩ | ⟨h, h'⟩ | ⟨x, y, h, h'⟩)
      · exact .inl (i c.1 q h)
      · obtain ⟨g, a, s⟩ := V0.go h c.1 q; cases s; exact .inr (.inl ⟨_, _, a⟩)
      · obtain ⟨g, a, s⟩ := V0.go h c.1 q; cases s; exact .inr (.inr (.inl ⟨a, j c.2.1 q h'⟩))
      · obtain ⟨g, a, s⟩ := V0.go h c.1 q
        cases s with | pair s s' => exact .inr (.inr (.inr ⟨_, _, a, l c.2.2 (.cons s' (.cons s q)) h'⟩))

/-! ## Programs with an input -/
def one (d : Data) (ρ : Env := .nil) : Env := .cons d.toVal ρ
/-- `p`, given `d`, answers `e`. -/
def Gives (p : Prog) (d e : Data) : Prop := Ev (one d) p e.toVal
def Answers (p : Prog) (d : Data) : Prop := ∃ r, Ev (one d) p r
/-- Two inputs: variable 1 is the text, variable 0 what the program in it is given. -/
def two (t d : Data) (ρ : Env := .nil) : Env := one d (one t ρ)
theorem two_data {U : Prog} (c : closedAt 2 U) {t d e : Data} {ρ ρ' : Env} (h : Ev (two t d ρ) U e.toVal) :
    Ev (two t d ρ') U e.toVal := by
  obtain ⟨r', a, s⟩ := V0.go h c (ρ' := two t d ρ') (.cons (.data d) (.cons (.data t) .zero)); rwa [s.data_l] at a

/-! ## The price -/
/-- `U` reads the programs in `T`: given the text of one and an input, it gives the data that the
program gives. -/
def Reads (T : Prog → Prop) (U : Prog) : Prop :=
  ∀ p, T p → closedAt 1 p → ∀ d e, Ev (two (rep p) d) U e.toVal ↔ Gives p d e
def yes : Data := .nil
def no : Data := .pair .nil .nil
/-- Ask `U` about the text in hand, given itself, and say otherwise. -/
def turned (U : Prog) : Prog := .split (.cons (.var 0) (.var 0)) .nil (.split U (.cons .nil .nil) .nil)
theorem turned_closed {U : Prog} (c : closedAt 2 U) : closedAt 1 (turned U) :=
  ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one⟩, trivial, closed_up (by omega) c, ⟨trivial, trivial⟩, trivial⟩
/-- What it says, by what `U` says. -/
theorem turned_ev {U : Prog} {d : Data} {r} : Ev (one d) (turned U) r ↔
    (Ev (two d d (one d)) U .nil ∧ r = no.toVal) ∨ ∃ x y, Ev (two d d (one d)) U (.pair x y) ∧ r = yes.toVal := by
  constructor
  · intro h
    cases h with
    | none a _ => cases a
    | some a b =>
      cases a with | cons a a' => cases a with | var a => cases a' with | var a' =>
      cases a; cases a'
      cases b with
      | none a b => cases b with | cons b b' => cases b; cases b'; exact .inl ⟨a, rfl⟩
      | some a b => cases b; exact .inr ⟨_, _, a, rfl⟩
  · rintro (⟨a, rfl⟩ | ⟨x, y, a, rfl⟩)
    · exact .some (.cons (.var rfl) (.var rfl)) (.none a (.cons .nil .nil))
    · exact .some (.cons (.var rfl) (.var rfl)) (.some a .nil)

/-- **Whatever reads a set of programs, this one, if it is in the set, gives no answer about
itself.** -/
theorem price {T U} (c : closedAt 2 U) (h : Reads T U) (t : T (turned U)) :
    ¬ Answers (turned U) (rep (turned U)) := by
  have k := h _ t (turned_closed c) (rep (turned U))
  rintro ⟨r, a⟩
  rcases turned_ev.1 a with ⟨b, rfl⟩ | ⟨x, y, b, rfl⟩
  · cases a.one ((k .nil).1 (two_data (e := .nil) c b))
  · cases b.one (two_data (e := yes) c ((k yes).2 a))
/-- **So where every program answers, none reads them all**, unless the one above is left out. -/
theorem all_answer {T : Prog → Prop} (all : ∀ p, T p → closedAt 1 p → ∀ d, Answers p d)
    (turn : ∀ U, T U → closedAt 2 U → T (turned U)) : ¬ ∃ U, T U ∧ closedAt 2 U ∧ Reads T U :=
  fun ⟨U, t, c, h⟩ => price c h (turn U t c) (all _ (turn U t c) (turned_closed c) _)

/-- No `lambda` and no calls. -/
def Plain : Prog → Prop
  | .var _ | .nil => True | .lam _ | .app _ _ => False
  | .cons a b => Plain a ∧ Plain b | .split c n p => Plain c ∧ Plain n ∧ Plain p
theorem plain_answers : ∀ (p : Prog) (k : Nat) (ρ : Env), Plain p → closedAt k p →
    (∀ i, i < k → ∃ d : Data, ρ.get i = some d.toVal) → ∃ d : Data, Ev ρ p d.toVal
  | .var n, _, _, _, c, h => (h n c).imp fun _ e => .var e
  | .nil, _, _, _, _, _ => ⟨.nil, .nil⟩
  | .cons a b, k, ρ, t, c, h => by
    obtain ⟨x, i⟩ := plain_answers a k ρ t.1 c.1 h; obtain ⟨y, j⟩ := plain_answers b k ρ t.2 c.2 h
    exact ⟨.pair x y, .cons i j⟩
  | .split q n p, k, ρ, t, c, h => by
    obtain ⟨x, i⟩ := plain_answers q k ρ t.1 c.1 h
    cases x with
    | nil => exact (plain_answers n k ρ t.2.1 c.2.1 h).imp fun _ j => .none i j
    | pair x y =>
      refine (plain_answers p (k+2) (.cons y.toVal (.cons x.toVal ρ)) t.2.2 c.2.2 ?_).imp fun _ j => .some i j
      intro m l
      match m with
      | 0 => exact ⟨y, rfl⟩ | 1 => exact ⟨x, rfl⟩ | m+2 => exact h m (by omega)
/-- **An example: without functions every program answers, and none of them reads them all.** -/
theorem without_functions : (∀ p, Plain p → closedAt 1 p → ∀ d, Answers p d) ∧
    ¬ ∃ U, Plain U ∧ closedAt 2 U ∧ Reads Plain U := by
  have a : ∀ p, Plain p → closedAt 1 p → ∀ d, Answers p d := fun p t c d => by
    obtain ⟨e, h⟩ := plain_answers p 1 (one d) t c (fun i l => ⟨d, by cases i with | zero => rfl | succ => omega⟩)
    exact ⟨_, h⟩
  exact ⟨a, all_answer a fun U t _ => ⟨⟨trivial, trivial⟩, trivial, t, ⟨trivial, trivial⟩, trivial⟩⟩

/-! ## The interpreter pays it -/
/-- The interpreter of `Kamea/Small/Basic.lean`, given a text and one input. -/
def reader : Prog := .app (.app (.app self self) (.var 1)) (.cons (.var 0) .nil)
theorem reader_closed : closedAt 2 reader := by simp [reader, self, body, lamB, call, closedAt]
theorem body_closed : closedAt 3 body := by simp [body, lamB, call, closedAt]
/-- Where the interpreter's body runs, with what is in scope left over. -/
def lvl (ρ : Env) (t d : Data) : Env :=
  .cons (.pair d.toVal .nil) (.cons t.toVal (.cons (.fn (.lam (.lam body)) ρ) ρ))
theorem lvl_same (ρ : Env) (t d : Data) : E0 3 (lvl ρ t d) (at3 (.pair d.toVal .nil) t.toVal) ∧
    E0 3 (at3 (.pair d.toVal .nil) t.toVal) (lvl ρ t d) :=
  ⟨.cons (.pair (.data d) .nil) (.cons (.data t) (.cons (.fn .zero body_closed_1) .zero)),
   .cons (.pair (.data d) .nil) (.cons (.data t) (.cons (.fn .zero body_closed_1) .zero))⟩
where body_closed_1 : closedAt 1 (.lam (.lam body)) := body_closed
theorem reader_in {ρ : Env} {t d : Data} {r} : Ev (two t d ρ) reader r ↔ Ev (lvl (two t d ρ) t d) body r := by
  constructor
  · intro h
    cases h with | app a b h => cases a with | app a a' a'' => cases a with | app f g i =>
    cases f; cases g; cases i; cases a''; cases a' with | var a' => cases a'; cases b with | cons b b' =>
    cases b'; cases b with | var b => cases b; exact h
  · exact fun h => .app (.app (.app .lam .lam .lam) (.var rfl) .lam) (.cons (.var rfl) .nil) h
theorem start (d : Data) : ER (one d) (.pair d.toVal .nil) := .cons (.data d) .nil
/-- **It reads them all.** -/
theorem reader_reads : Reads (fun _ => True) reader := by
  intro p _ c d e
  refine reader_in.trans ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨r, a, s⟩ := V0.go h body_closed (lvl_same _ _ _).1
    rw [s.data_l] at a; obtain ⟨n, a⟩ := a.he
    obtain ⟨r, b, s⟩ := sound _ p _ _ _ (start d) c a; rwa [s.data_r] at b
  · obtain ⟨n, r, a, s⟩ := complete h _ (start d) c
    rw [s.data_l] at a
    obtain ⟨r, b, s⟩ := V0.go (HE.ev _ a) body_closed (lvl_same (two (rep p) d) _ _).2
    rwa [s.data_l] at b
/-- So here is a program that gives no answer. -/
theorem turned_silent : ¬ Answers (turned reader) (rep (turned reader)) := price reader_closed reader_reads trivial

/-! It does not go wrong. For that, the interpreter goes wrong only where the program does. -/
section
variable {n : Nat} {ρ : Env} {u o v : Val}
theorem e_var {i} : Ev ρ (.var i) v ↔ ρ.get i = some v := ⟨fun h => by cases h; assumption, .var⟩
theorem e_nil : Ev ρ .nil v ↔ v = .nil := ⟨fun h => by cases h; rfl, fun h => h ▸ .nil⟩
/-- One of the interpreter's calls of itself. -/
theorem call_ev {s p e : Prog} {d : Val} (hs : Ev ρ s selfV) (hp : Ev ρ p d) (h : Ev ρ e u) :
    Ev ρ (call s p e) o ↔ Ev (at3 u d) body o := by
  constructor
  · intro k
    cases k with | app a b k => cases a with | app a a' a'' => cases a with | app f g i =>
    cases hs.one f; cases hs.one g; cases i; cases hp.one a'; cases a''; cases h.one b; exact k
  · exact fun k => .app (.app (.app hs hs .lam) hp .lam) h k
theorem lam_fine : ∀ {n ρ b}, ¬ W n ρ (.lam b) | 0, _, _, h => h | _+1, _, _, h => h
theorem call_wr {i j : Nat} {e : Prog} {d : Val} (hs : ρ.get i = some selfV) (hp : ρ.get j = some d) (h : Ev ρ e u)
    (he : ¬ wr (W n) ρ e) (k : wr (W n) ρ (call (.var i) (.var j) e)) : W n (at3 u d) body := by
  rcases k with ((k | k | ⟨v, k, g⟩ | ⟨b, σ, w, k, k', k''⟩) | k | ⟨v, k, g⟩ | ⟨b, σ, w, k, k', k''⟩) | k | ⟨v, k, g⟩ | ⟨b, σ, w, k, k', k''⟩
  · cases hs.symm.trans k
  · cases hs.symm.trans k
  · cases k with | var k => cases hs.symm.trans k; exact (g _ _ rfl).elim
  · cases k with | var k => cases hs.symm.trans k; exact (lam_fine k'').elim
  · cases hp.symm.trans k
  · cases (Ev.app (.var hs) (.var hs) .lam).one k; exact (g _ _ rfl).elim
  · cases (Ev.app (.var hs) (.var hs) .lam).one k; exact (lam_fine k'').elim
  · exact (he k).elim
  · cases (Ev.app (.app (.var hs) (.var hs) .lam) (.var hp) .lam).one k; exact (g _ _ rfl).elim
  · cases (Ev.app (.app (.var hs) (.var hs) .lam) (.var hp) .lam).one k; cases h.one k'; exact k''
variable {aw : Env → Prog → Prop} {a b : Prog} {x y : Val}
theorem s_nil {i} (h : ρ.get i = some .nil) : wr aw ρ (.split (.var i) a b) ↔ wr aw ρ a := by simp [wr, e_var, h]
theorem s_pair {i} (h : ρ.get i = some (.pair x y)) : wr aw ρ (.split (.var i) a b) ↔ wr aw (.cons y (.cons x ρ)) b := by
  simp [wr, e_var, h]
end
theorem back_ev {ρ p u r'} (hu : ER ρ u) (c : closedAt ρ.len p) (h : Ev (at3 u (rep p).toVal) body r') :
    ∃ r, Ev ρ p r ∧ VR r r' := let ⟨n, h⟩ := h.he; sound _ p ρ u r' hu c h
theorem var_fine : ∀ n i ρ u, ER ρ u → i < ρ.len → ¬ W n (at3 u (repVar i).toVal) body
  | 0, _, _, _, _, _ => fun h => h
  | n+1, 0, _, _, .cons _ _, _ => fun h => by
    rw [W, body, s_pair rfl, s_nil rfl, s_nil rfl, s_pair rfl] at h; cases h
  | n+1, i+1, _, _, .cons _ q, l => fun h => by
    obtain ⟨x, y, e⟩ : ∃ x y, repVar i = .pair x y := by cases i <;> exact ⟨_, _, rfl⟩
    have ih := var_fine n i _ _ q (by simpa [Env.len] using l)
    rw [e] at ih
    simp only [repVar, e] at h
    rw [W, body, s_pair rfl, s_nil rfl, s_pair rfl, s_pair rfl] at h
    exact ih (call_wr rfl rfl (.var rfl) (by simp [wr, Env.get]) h)
/-- **The interpreter goes wrong only on a program that does**, and no sooner. -/
theorem wrong_back : ∀ n p ρ u, ER ρ u → closedAt ρ.len p → W n (at3 u (rep p).toVal) body → W n ρ p := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro p ρ u hu c h
  cases n with
  | zero => exact h
  | succ n =>
  have up : ∀ {q : Prog} {τ v}, ER τ v → closedAt τ.len q → W n (at3 v (rep q).toVal) body → wr (W n) τ q :=
    fun a b h => W_step _ _ _ (ih n (by omega) _ _ _ a b h)
  cases p with
  | var i => exact (var_fine _ i _ _ hu c h).elim
  | lam b =>
    rw [rep, W, body] at h
    simp only [Data.toVal, tag] at h
    rw [s_pair rfl, s_pair rfl, s_nil rfl] at h; exact h
  | nil => rw [rep, W, body, s_nil rfl] at h; exact h
  | app f x =>
    rw [rep, W, body] at h
    simp only [Data.toVal, tag] at h
    rw [s_pair rfl, s_pair rfl, s_pair rfl, s_nil rfl, s_pair rfl] at h
    rcases h with h | h | ⟨v, h, g⟩ | ⟨g, σ, w, h, h', k⟩
    · exact .inl (up hu c.1 (call_wr rfl rfl (.var rfl) (by simp [wr, Env.get, at3]) h))
    · exact .inr (.inl (up hu c.2 (call_wr rfl rfl (.var rfl) (by simp [wr, Env.get, at3]) h)))
    · obtain ⟨r, a, s⟩ := back_ev hu c.1 (by refine (call_ev ?_ ?_ ?_).1 h <;> exact .var rfl)
      refine .inr (.inr (.inl ⟨r, a, fun b σ e => ?_⟩))
      subst e; cases s; exact g _ _ rfl
    · obtain ⟨r, a, s⟩ := back_ev hu c.1 (by refine (call_ev ?_ ?_ ?_).1 h <;> exact .var rfl); obtain ⟨r', a', s'⟩ := back_ev hu c.2 (by refine (call_ev ?_ ?_ ?_).1 h' <;> exact .var rfl)
      generalize e : Val.fn g σ = z at s
      cases s with
      | nil => cases e
      | pair => cases e
      | fn q d =>
        cases e
        refine .inr (.inr (.inr ⟨_, _, _, a, a', ?_⟩))
        cases n with
        | zero => exact k
        | succ m =>
          refine W_step _ _ _ (ih m (by omega) _ _ _ (.cons s' q) d ?_)
          exact call_wr (u := .pair w _) rfl rfl (.cons (.var rfl) (.var rfl)) (by simp [wr, Env.get, at3]) k
  | cons a b =>
    rw [rep, W, body] at h
    simp only [Data.toVal, tag] at h
    rw [s_pair rfl, s_pair rfl, s_pair rfl, s_pair rfl, s_nil rfl, s_pair rfl] at h
    rcases h with h | h
    · exact .inl (up hu c.1 (call_wr rfl rfl (.var rfl) (by simp [wr, Env.get, at3]) h))
    · exact .inr (up hu c.2 (call_wr rfl rfl (.var rfl) (by simp [wr, Env.get, at3]) h))
  | split t a b =>
    rw [rep, W, body] at h
    simp only [Data.toVal, tag] at h
    rw [s_pair rfl, s_pair rfl, s_pair rfl, s_pair rfl, s_pair rfl, s_pair rfl, s_pair rfl] at h
    rcases h with h | ⟨g, σ, h⟩ | ⟨h, k⟩ | ⟨x, y, h, k⟩
    · exact .inl (up hu c.1 (call_wr rfl rfl (.var rfl) (by simp [wr, Env.get, at3]) h))
    · obtain ⟨r, a, s⟩ := back_ev hu c.1 (by refine (call_ev ?_ ?_ ?_).1 h <;> exact .var rfl)
      generalize e : Val.fn g σ = z at s
      cases s with
      | nil => cases e
      | pair => cases e
      | fn => exact .inr (.inl ⟨_, _, a⟩)
    · obtain ⟨r, a, s⟩ := back_ev hu c.1 (by refine (call_ev ?_ ?_ ?_).1 h <;> exact .var rfl)
      cases VR.data_r (d := .nil) s
      exact .inr (.inr (.inl ⟨a, up hu c.2.1 (call_wr rfl rfl (.var rfl) (by simp [wr, Env.get, at3]) k)⟩))
    · obtain ⟨r, a, s⟩ := back_ev hu c.1 (by refine (call_ev ?_ ?_ ?_).1 h <;> exact .var rfl)
      generalize e : Val.pair x y = z at s
      cases s with
      | nil => cases e
      | fn => cases e
      | pair s s' =>
        cases e
        exact .inr (.inr (.inr ⟨_, _, a, up (.cons s' (.cons s hu)) c.2.2
          (call_wr (u := .pair y (.pair x u)) rfl rfl (.cons (.var rfl) (.cons (.var rfl) (.var rfl))) (by simp [wr, Env.get, at3]) k)⟩))

/-- **Asked about itself through the interpreter, and told to say otherwise, a program runs for
ever.** To go wrong it would have to have gone wrong already, one call sooner. -/
theorem turned_endless : Endless (one (rep (turned reader))) (turned reader) := by
  refine ⟨turned_silent, fun ⟨n, h⟩ => ?_⟩
  generalize e : rep (turned reader) = t at h
  induction n with
  | zero => exact h
  | succ n ih =>
    refine ih ?_
    have no : ∀ r, ¬ Ev (two t t (one t)) reader r := fun r a => by
      obtain ⟨r', a, _⟩ := V0.go (reader_in.1 a) body_closed (lvl_same _ _ _).1
      rw [← e] at a
      obtain ⟨r, a, _⟩ := back_ev (start (rep (turned reader))) (turned_closed reader_closed) a
      exact turned_silent ⟨r, a⟩
    rcases h with (h | h) | ⟨b, σ, h⟩ | ⟨h, _⟩ | ⟨x, y, h, k⟩
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h with | cons h h' => cases h with | var h => cases h' with | var h' =>
      cases h; cases h'
      rcases k with k | ⟨b, σ, k⟩ | ⟨k, _⟩ | ⟨x, y, k, _⟩
      · have fine : ¬ wr (W n) (two t t (one t)) (.cons (.var 0) .nil) := by simp [wr, two, one, Env.get]
        have sf : ∀ {f}, Ev (two t t (one t)) (.app self self) f → f = _ := fun h => h.one (.app .lam .lam .lam)
        have in_ : W n (lvl (two t t (one t)) t t) body := by
          rcases k with ((k | k | ⟨v, k, g⟩ | ⟨b, σ, w, k, k', k''⟩) | k | ⟨v, k, g⟩ | ⟨b, σ, w, k, k', k''⟩) | k | ⟨v, k, g⟩ | ⟨b, σ, w, k, k', k''⟩
          · exact k.elim
          · exact k.elim
          · cases k; exact (g _ _ rfl).elim
          · cases k; exact (lam_fine k'').elim
          · cases k
          · cases sf k; exact (g _ _ rfl).elim
          · cases sf k; exact (lam_fine k'').elim
          · exact (fine k).elim
          · cases (Ev.app (.app .lam .lam .lam) (.var rfl) .lam).one k; exact (g _ _ rfl).elim
          · cases (Ev.app (.app .lam .lam .lam) (.var rfl) .lam).one k
            cases (Ev.cons (.var rfl) .nil).one k'; exact k''
        have := W_same n body body_closed (lvl_same _ _ _).1 in_
        rw [← e] at this
        exact e ▸ wrong_back n _ _ _ (start (rep (turned reader))) (turned_closed reader_closed) this
      all_goals exact (no _ k).elim

/-! ## What no program can say -/
/-- Ask `H` about the text in hand, and do otherwise: run for ever if told that an answer comes. -/
def contrary (H : Prog) : Prog := .split H Loop .nil
theorem contrary_answers {H : Prog} {d : Data} : Answers (contrary H) d ↔ ∃ x y, Ev (one d) H (.pair x y) :=
  ⟨fun ⟨_, h⟩ => by cases h with | none _ b => exact (no_end b).elim | some a _ => exact ⟨_, _, a⟩,
   fun ⟨_, _, h⟩ => ⟨_, .some h .nil⟩⟩
theorem contrary_closed {H : Prog} (c : closedAt 1 H) : closedAt 1 (contrary H) :=
  ⟨c, by simp [Loop, closedAt], trivial⟩
/-- No program says of each program whether an answer comes when it is given its own text. -/
theorem no_deciding_own : ¬ ∃ H, closedAt 1 H ∧ ∀ p, closedAt 1 p →
    (Answers p (rep p) → Gives H (rep p) yes) ∧ (¬ Answers p (rep p) → Gives H (rep p) no) := by
  rintro ⟨H, c, h⟩
  obtain ⟨a, b⟩ := h _ (contrary_closed c)
  by_cases q : Answers (contrary H) (rep (contrary H))
  · obtain ⟨x, y, k⟩ := contrary_answers.1 q; cases (a q).one k
  · exact q (contrary_answers.2 ⟨_, _, b q⟩)
/-- **No program says of each program and input whether an answer comes.** -/
theorem no_deciding : ¬ ∃ H, closedAt 2 H ∧ ∀ p, closedAt 1 p → ∀ d,
    (Answers p d → Ev (two (rep p) d) H yes.toVal) ∧ (¬ Answers p d → Ev (two (rep p) d) H no.toVal) := by
  rintro ⟨H, c, h⟩
  refine no_deciding_own ⟨.split (.cons (.var 0) (.var 0)) .nil H,
    ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one⟩, trivial, closed_up (by omega) c⟩, fun p cp => ?_⟩
  have go : ∀ {e : Data}, Ev (two (rep p) (rep p)) H e.toVal → Gives (.split (.cons (.var 0) (.var 0)) .nil H) (rep p) e :=
    fun k => .some (.cons (.var rfl) (.var rfl)) (two_data (ρ' := one (rep p)) c k)
  exact ⟨fun q => go ((h p cp _).1 q), fun q => go ((h p cp _).2 q)⟩

theorem repVar_inj : ∀ {i j}, repVar i = repVar j → i = j
  | 0, 0, _ => rfl
  | 0, j+1, h => by cases j <;> cases h
  | i+1, 0, h => by cases i <;> cases h
  | i+1, j+1, h => by injection h with _ h; rw [repVar_inj h]
theorem rep_inj : ∀ {p q : Prog}, rep p = rep q → p = q := by
  intro p
  induction p with
  | var i => intro q h; cases q <;> first | (exact congrArg _ (repVar_inj h)) | (cases i <;> cases h)
  | lam b i => intro q h; cases q with
    | var j => cases j <;> cases h
    | lam => simp only [rep, Data.pair.injEq, true_and] at h; rw [i h]
    | _ => cases h
  | nil => intro q h; cases q with | var j => cases j <;> cases h | nil => rfl | _ => cases h
  | app f x i j => intro q h; cases q with
    | var j => cases j <;> cases h
    | app => simp only [rep, Data.pair.injEq, true_and] at h; rw [i h.1, j h.2]
    | _ => cases h
  | cons f x i j => intro q h; cases q with
    | var j => cases j <;> cases h
    | cons => simp only [rep, Data.pair.injEq, true_and] at h; rw [i h.1, j h.2]
    | _ => cases h
  | split f x y i j k => intro q h; cases q with
    | var j => cases j <;> cases h
    | split => simp only [rep, Data.pair.injEq, true_and] at h; rw [i h.1, j h.2.1, k h.2.2]
    | _ => cases h
/-- Yes to the text of a program that answers when given that text; no to all else. -/
noncomputable def own (d : Data) : Data :=
  open Classical in if ∃ p, d = rep p ∧ closedAt 1 p ∧ Answers p d then yes else no
/-- **An answer for every data, by one definite rule, and no program gives them all.** -/
theorem missing : ¬ ∃ H, closedAt 1 H ∧ ∀ d, Gives H d (own d) := by
  rintro ⟨H, c, h⟩
  refine no_deciding_own ⟨H, c, fun p cp => ⟨fun q => ?_, fun q => ?_⟩⟩
  · have := h (rep p); rwa [own, if_pos ⟨p, rfl, cp, q⟩] at this
  · have := h (rep p); rwa [own, if_neg fun ⟨p', e, _, a⟩ => q (by cases rep_inj e; exact a)] at this

#print axioms endless_goes_on
#print axioms price
#print axioms all_answer
#print axioms without_functions
#print axioms reader_reads
#print axioms wrong_back
#print axioms turned_endless
#print axioms no_deciding
#print axioms missing
end Kamea.Small.Price
