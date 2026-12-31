import Mathlib.Data.List.Basic

/-!
# Which languages can read themselves

A language here is what its closed programs come to, and calling. Programs can be put together
from calls, and there is data, some of it in pairs, which programs build and take apart. Nothing
is said of syntax, text or an interpreter.

* `self_reading`: some program reads every value from data just when the values have finitely
  many beginnings; and just then there is a most general way of writing values as data.
* `no_writing`: if functions are known only by calling, and each datum can be recognised, no
  program writes every value down.
* `pairing`: the two together.

With numbers for data, the first is close to Theorem 3.5 of Faber and van Oosten, *More on
geometric morphisms between realizability toposes* (2014).
-/

namespace Kamea.Features

/-- **A language, seen from inside**: what its closed programs come to, and calling.
`k`, `s`: programs can be put together from calls. `dat`: there is data, which can be shown;
some of it is built in pairs, and programs can build and take apart. No syntax, no text, no
interpreter, and nothing about how a function is given. -/
structure Lang where
  V : Type
  App : V → V → V → Prop
  one : ∀ {f x r r'}, App f x r → App f x r' → r = r'
  k : V
  s : V
  k_is : ∀ x, ∃ kx, App k x kx ∧ ∀ y r, App kx y r ↔ r = x
  s_is : ∀ f, ∃ sf, App s f sf ∧ ∀ g, ∃ sg, App sf g sg ∧
    ∀ x r, App sg x r ↔ ∃ a b, App f x a ∧ App g x b ∧ App a b r
  D : Type
  dat : D → V
  dat_inj : ∀ {d d'}, dat d = dat d' → d = d'
  nil : D
  pair : D → D → D
  nil_ne : ∀ x y, nil ≠ pair x y
  join : ∃ c, ∀ x y, ∃ g, App c (dat x) g ∧ App g (dat y) (dat (pair x y))
  split : ∀ a g, ∃ q, App q (dat nil) a ∧
    ∀ x y r, (∃ h, App g (dat x) h ∧ App h (dat y) r) → App q (dat (pair x y)) r

namespace Lang
variable (L : Lang)

def App2 (f x y r : L.V) : Prop := ∃ g, L.App f x g ∧ L.App g y r
def App3 (f x y z r : L.V) : Prop := ∃ g, L.App f x g ∧ L.App2 g y z r
/-- No program, given either, shows data that it does not show given the other. -/
def Alike (v w : L.V) : Prop := ∀ q d, L.App q v (L.dat d) ↔ L.App q w (L.dat d)

/-- Had by calling, from what `G` has and from data. -/
inductive Gen (G : L.V → Prop) : L.V → Prop
  | prim {v} : G v → Gen G v
  | dat (d) : Gen G (L.dat d)
  | call {f x r} : Gen G f → Gen G x → L.App f x r → Gen G r

/-- **Feature: finitely many beginnings.** Everything is had, by calling, from data and a finite
list of values (as far as programs can tell). -/
def Finite : Prop := ∃ l : List L.V, ∀ v, ∃ w, L.Gen (· ∈ l) w ∧ L.Alike v w
/-- **Feature: a function can only be called.** All that is asked is the emptiest case: two put
together from two parts by `s`, neither of which ever answers, are not told apart. -/
def Opaque : Prop := ∀ a b a' b' f g, L.App2 L.s a b f → L.App2 L.s a' b' g →
  (∀ x r, ¬ L.App f x r) → (∀ x r, ¬ L.App g x r) → L.Alike f g
/-- **Feature: data can be recognised**: for each, some program answers on it and on no other. -/
def Recognises : Prop := ∀ d, ∃ q, (∃ r, L.App q (L.dat d) r) ∧ ∀ d', d' ≠ d → ∀ r, ¬ L.App q (L.dat d') r

/-! ### Ways of writing -/
/-- `q` reads the way of writing `W`. -/
def Reads (q : L.V) (W : L.D → L.V → Prop) : Prop := ∀ t v, W t v → ∃ r, L.App q (L.dat t) r ∧ L.Alike v r
def Readable (W : L.D → L.V → Prop) : Prop := ∃ q, L.Reads q W
def Covers (W : L.D → L.V → Prop) : Prop := ∀ v, ∃ t, W t v
/-- A program turns writings of the first kind into writings of the second. -/
def Into (W W' : L.D → L.V → Prop) : Prop :=
  ∃ g, ∀ t v, W t v → ∃ t', L.App g (L.dat t) (L.dat t') ∧ W' t' v
def MostGeneral (W : L.D → L.V → Prop) : Prop := L.Readable W ∧ ∀ W', L.Readable W' → L.Into W' W

variable {L}

/-! ## Putting programs together -/
inductive Tm (L : Lang) | var (n : Nat) | c (v : L.V) | app (a b : Tm L)
def cons (x : L.V) (ρ : Nat → L.V) : Nat → L.V | 0 => x | n+1 => ρ n
def E (ρ : Nat → L.V) : Tm L → L.V → Prop
  | .var n, r => r = ρ n
  | .c v, r => r = v
  | .app a b, r => ∃ f w, E ρ a f ∧ E ρ b w ∧ L.App f w r
theorem E.one {ρ : Nat → L.V} : ∀ {t : Tm L} {r r'}, E ρ t r → E ρ t r' → r = r'
  | .var _, _, _, h, k => Eq.trans h (Eq.symm k)
  | .c _, _, _, h, k => Eq.trans h (Eq.symm k)
  | .app _ _, _, _, ⟨_, _, a, b, c⟩, ⟨_, _, a', b', c'⟩ => by cases E.one a a'; cases E.one b b'; exact L.one c c'
def lam : Tm L → Tm L
  | .var 0 => .app (.app (.c L.s) (.c L.k)) (.c L.k)
  | .var (n+1) => .app (.c L.k) (.var n)
  | .c v => .app (.c L.k) (.c v)
  | .app a b => .app (.app (.c L.s) (lam a)) (lam b)
theorem lam_is : ∀ (t : Tm L) (ρ), ∃ f, E ρ (lam t) f ∧ ∀ x r, L.App f x r ↔ E (cons x ρ) t r
  | .var 0, ρ => by
    obtain ⟨a, ha, h⟩ := L.s_is L.k; obtain ⟨b, hb, h⟩ := h L.k
    refine ⟨b, ⟨_, _, ⟨_, _, rfl, rfl, ha⟩, rfl, hb⟩, fun x r => (h x r).trans ⟨?_, ?_⟩⟩
    · rintro ⟨u, v, h1, h2, h3⟩
      obtain ⟨kx, e, q⟩ := L.k_is x; cases L.one e h1; exact (q _ _).1 h3
    · intro e; obtain ⟨kx, h1, q⟩ := L.k_is x; exact ⟨_, _, h1, h1, (q _ _).2 e⟩
  | .var (n+1), ρ => by
    obtain ⟨a, h, q⟩ := L.k_is (ρ n); exact ⟨a, ⟨_, _, rfl, rfl, h⟩, fun x r => q x r⟩
  | .c v, ρ => by
    obtain ⟨a, h, q⟩ := L.k_is v; exact ⟨a, ⟨_, _, rfl, rfl, h⟩, fun x r => q x r⟩
  | .app a b, ρ => by
    obtain ⟨f, hf, p⟩ := lam_is a ρ; obtain ⟨g, hg, q⟩ := lam_is b ρ
    obtain ⟨u, hu, h⟩ := L.s_is f; obtain ⟨v, hv, h⟩ := h g
    refine ⟨v, ⟨_, _, ⟨_, _, rfl, hf, hu⟩, hg, hv⟩, fun x r => (h x r).trans ?_⟩
    exact exists_congr fun _ => exists_congr fun _ => and_congr (p _ _) (and_congr (q _ _) Iff.rfl)
theorem lam_comb {a b : Tm L} {ρ f} (h : E ρ (lam (.app a b)) f) : ∃ u w, L.App2 L.s u w f := by
  obtain ⟨_, _, ⟨_, _, h1, h2, h3⟩, h4, h5⟩ := h; cases h1; exact ⟨_, _, _, h3, h5⟩
theorem lam_has {t : Tm L} {ρ f} (h : E ρ (lam t) f) {x r} : L.App f x r ↔ E (cons x ρ) t r := by
  obtain ⟨g, k, q⟩ := lam_is t ρ; cases h.one k; exact q x r
theorem lam2_is (t : Tm L) (ρ) : ∃ f, E ρ (lam (lam t)) f ∧ ∀ x y r, L.App2 f x y r ↔ E (cons y (cons x ρ)) t r := by
  obtain ⟨f, h, q⟩ := lam_is (lam t) ρ
  refine ⟨f, h, fun x y r => ⟨?_, fun k => ?_⟩⟩
  · rintro ⟨g, a, b⟩; exact (lam_has ((q _ _).1 a)).1 b
  · obtain ⟨g, a, b⟩ := lam_is t (cons x ρ); exact ⟨g, (q _ _).2 a, (b _ _).2 k⟩
def ρ0 (L : Lang) : Nat → L.V := fun _ => L.k
/-- Any program with one variable is a value. -/
theorem fn1 (t : Tm L) : ∃ f : L.V, ∀ x r, L.App f x r ↔ E (cons x (ρ0 L)) t r :=
  let ⟨f, _, h⟩ := lam_is t (ρ0 L); ⟨f, h⟩
theorem fn2 (t : Tm L) : ∃ f : L.V, ∀ x y r, L.App2 f x y r ↔ E (cons y (cons x (ρ0 L))) t r :=
  let ⟨f, _, h⟩ := lam2_is t (ρ0 L); ⟨f, h⟩
theorem const (v : L.V) : ∃ f, ∀ x r, L.App f x r ↔ r = v := fn1 (.c v)
/-- A function can be about itself. -/
theorem fix (h : L.V) : ∃ e, (∃ a b, L.App2 L.s a b e) ∧ ∀ x r, L.App e x r ↔ L.App2 h e x r := by
  obtain ⟨A, hA⟩ := fn1 (lam (.app (.app (.c h) (.app (.var 1) (.var 1))) (.var 0)))
  obtain ⟨e, k, q⟩ := lam_is (.app (.app (.c h) (.app (.var 1) (.var 1))) (.var 0)) (cons A (ρ0 L))
  have self := (hA _ _).2 k
  refine ⟨e, lam_comb k, fun x r => (q x r).trans ⟨?_, ?_⟩⟩
  · rintro ⟨g, w, ⟨h', y, rfl, ⟨_, _, rfl, rfl, a⟩, b⟩, rfl, c⟩
    cases L.one self a; exact ⟨g, b, c⟩
  · rintro ⟨g, a, b⟩; exact ⟨g, x, ⟨_, _, rfl, ⟨_, _, rfl, rfl, self⟩, a⟩, rfl, b⟩

/-! ## Likeness -/
theorem Alike.refl (v : L.V) : L.Alike v v := fun _ _ => .rfl
theorem Alike.symm {v w : L.V} (h : L.Alike v w) : L.Alike w v := fun q d => (h q d).symm
theorem Alike.trans {u v w : L.V} (h : L.Alike u v) (k : L.Alike v w) : L.Alike u w := fun q d => (h q d).trans (k q d)
/-- Data is like nothing but itself. -/
theorem Alike.data {v : L.V} {d} (h : L.Alike v (L.dat d)) : v = L.dat d := by
  obtain ⟨i, hi⟩ := fn1 (L := L) (.var 0); exact ((hi _ _).1 ((h i d).2 ((hi _ _).2 rfl))).symm
/-- Put into any program, like values lead to like values, or neither leads to any. -/
theorem Alike.thru {v v' : L.V} (h : L.Alike v v') (t : Tm L) {ρ r} (k : E (cons v ρ) t r) :
    ∃ r', E (cons v' ρ) t r' ∧ L.Alike r r' := by
  have see : ∀ (t : Tm L) d, E (cons v ρ) t (L.dat d) ↔ E (cons v' ρ) t (L.dat d) := fun t d => by
    obtain ⟨f, _, q⟩ := lam_is t ρ; exact (q _ _).symm.trans ((h f d).trans (q _ _))
  obtain ⟨c, hc⟩ := const (L.dat L.nil)
  obtain ⟨_, r', _, k', _⟩ := (see (.app (.c c) t) L.nil).1 ⟨_, _, rfl, k, (hc _ _).2 rfl⟩
  refine ⟨r', k', fun q d => ?_⟩
  have put : ∀ {ρ r}, E ρ t r → (L.App q r (L.dat d) ↔ E ρ (.app (.c q) t) (L.dat d)) := fun k =>
    ⟨fun h => ⟨_, _, rfl, k, h⟩, fun ⟨_, _, e, k', h⟩ => by cases e; cases E.one k k'; exact h⟩
  exact (put k).trans ((see _ _).trans (put k').symm)
/-- **Calls respect likeness.** Nothing is needed but that programs can be put together. -/
theorem app_alike {f f' w w' r : L.V} (a : L.Alike f f') (b : L.Alike w w') (h : L.App f w r) :
    ∃ r', L.App f' w' r' ∧ L.Alike r r' := by
  obtain ⟨r1, ⟨_, _, e, e', h1⟩, a1⟩ := a.thru (.app (.var 0) (.c w)) (ρ := ρ0 L) ⟨_, _, rfl, rfl, h⟩
  change _ = f' at e; change _ = w at e'; rw [e, e'] at h1
  obtain ⟨r2, ⟨_, _, e, e', h2⟩, a2⟩ := b.thru (.app (.c f') (.var 0)) (ρ := ρ0 L) ⟨_, _, rfl, rfl, h1⟩
  change _ = f' at e; change _ = w' at e'; rw [e, e'] at h2
  exact ⟨r2, h2, a1.trans a2⟩

/-! ## The interpreter, had from the features -/
/-- Is it nil, or a pair? The first of two is called on nil, or the second on the parts. -/
theorem cases_ : ∃ c : L.V, (∀ a g r, L.App a (L.dat L.nil) r → L.App3 c (L.dat L.nil) a g r) ∧
    ∀ x y a g r, L.App2 g (L.dat x) (L.dat y) r → L.App3 c (L.dat (L.pair x y)) a g r := by
  obtain ⟨a0, h0⟩ := fn2 (L := L) (.app (.var 1) (.c (L.dat L.nil)))
  obtain ⟨g0, _, h1⟩ := lam2_is (L := L) (lam (lam (.app (.app (.var 0) (.var 3)) (.var 2)))) (ρ0 L)
  obtain ⟨c, p, q⟩ := L.split a0 g0
  refine ⟨c, fun a g r h => ⟨_, p, (h0 _ _ _).2 ⟨_, _, rfl, rfl, h⟩⟩, fun x y a g r ⟨h, h2, h3⟩ => ?_⟩
  obtain ⟨f, k, e⟩ := lam2_is (L := L) (.app (.app (.var 0) (.var 3)) (.var 2)) (cons (L.dat y) (cons (L.dat x) (ρ0 L)))
  exact ⟨f, q _ _ _ ((h1 _ _ _).2 k), (e _ _ _).2 ⟨_, _, ⟨_, _, rfl, rfl, h2⟩, rfl, h3⟩⟩

/-- **Text.** The marks are data. A program is some data, or a call, or one of the beginnings. -/
def num (L : Lang) : Nat → L.D | 0 => L.nil | n+1 => L.pair L.nil (num L n)
def quoteT (d : L.D) : L.D := L.pair L.nil d
def callT (t u : L.D) : L.D := L.pair (L.pair L.nil L.nil) (L.pair t u)
def primT (i : Nat) : L.D := L.pair (L.pair L.nil (L.pair L.nil L.nil)) (num L i)
/-- `t` is a program that comes to `v`. -/
inductive Runs (l : List L.V) : L.D → L.V → Prop
  | quote (d) : Runs l (quoteT d) (L.dat d)
  | call {t u f w r} : Runs l t f → Runs l u w → L.App f w r → Runs l (callT t u) r
  | prim {i v} : l[i]? = some v → Runs l (primT i) v
def Text (l : List L.V) (t : L.D) (v : L.V) : Prop := ∃ w, Runs l t w ∧ L.Alike v w

theorem look : ∀ l : List L.V, ∃ q, ∀ i v, l[i]? = some v → L.App q (L.dat (num L i)) v
  | [] => ⟨L.k, fun i v h => by simp at h⟩
  | a :: l => by
    obtain ⟨q, h⟩ := look l
    obtain ⟨g, hg⟩ := fn2 (L := L) (.app (.c q) (.var 0))
    obtain ⟨p, h1, h2⟩ := L.split a g
    refine ⟨p, fun i v e => ?_⟩
    cases i with
    | zero => cases e; exact h1
    | succ i => exact h2 _ _ _ ((hg _ _ _).2 ⟨_, _, rfl, rfl, h _ _ (by simpa using e)⟩)

/-- **The interpreter is a conclusion**: it needs that data can be taken apart, that programs can
be put together, and that the beginnings are finitely many. -/
theorem interpreter (l : List L.V) : ∃ q, ∀ t v, Runs l t v → L.App q (L.dat t) v := by
  obtain ⟨c, cn, cp⟩ := cases_ (L := L)
  obtain ⟨lk, hl⟩ := look l
  let c3 (z a g : Tm L) : Tm L := .app (.app (.app (.c c) z) a) g
  let two : Tm L := lam (lam (.app (.app (.var 8) (.var 1)) (.app (.var 8) (.var 0))))
  let N : Tm L := lam (c3 (.var 3) (.c L.k) two)
  let P : Tm L := lam (lam (.app (.c lk) (.var 4)))
  let B : Tm L := lam (lam (c3 (.var 0) N P))
  let A : Tm L := lam (lam (c3 (.var 1) (.app (.c L.k) (.var 0)) B))
  have put : ∀ {ρ z a g vz va vg r}, E ρ z vz → E ρ a va → E ρ g vg → L.App3 c vz va vg r → E ρ (c3 z a g) r :=
    fun hz ha hg ⟨_, h1, _, h2, h3⟩ => ⟨_, _, ⟨_, _, ⟨_, _, rfl, hz, h1⟩, ha, h2⟩, hg, h3⟩
  obtain ⟨h, hh⟩ := fn2 (L := L) (c3 (.var 0) (.c L.k) A)
  obtain ⟨e, _, he⟩ := fix h
  refine ⟨e, fun t v r => ?_⟩
  induction r with
  | quote d =>
    refine (he _ _).2 ((hh _ _ _).2 ?_)
    obtain ⟨fA, eA, a⟩ := lam2_is (c3 (.var 1) (.app (.c L.k) (.var 0)) B) (cons (L.dat (quoteT d)) (cons e (ρ0 L)))
    refine put rfl rfl eA (cp _ _ _ _ _ ((a _ _ _).2 ?_))
    obtain ⟨fB, eB, -⟩ := lam2_is (c3 (.var 0) N P) (cons (L.dat d) (cons (L.dat L.nil) (cons (L.dat (quoteT d)) (cons e (ρ0 L)))))
    obtain ⟨kd, h1, h2⟩ := L.k_is (L.dat d)
    exact put rfl ⟨_, _, rfl, rfl, h1⟩ eB (cn _ _ _ ((h2 _ _).2 rfl))
  | @call t u f w r _ _ h3 i1 i2 =>
    refine (he _ _).2 ((hh _ _ _).2 ?_)
    obtain ⟨fA, eA, a⟩ := lam2_is (c3 (.var 1) (.app (.c L.k) (.var 0)) B) (cons (L.dat (callT t u)) (cons e (ρ0 L)))
    refine put rfl rfl eA (cp _ _ _ _ _ ((a _ _ _).2 ?_))
    obtain ⟨fB, eB, b⟩ := lam2_is (c3 (.var 0) N P) (cons (L.dat (L.pair t u)) (cons (L.dat (L.pair L.nil L.nil))
      (cons (L.dat (callT t u)) (cons e (ρ0 L)))))
    obtain ⟨kd, h1, -⟩ := L.k_is (L.dat (L.pair t u))
    refine put rfl ⟨_, _, rfl, rfl, h1⟩ eB (cp _ _ _ _ _ ((b _ _ _).2 ?_))
    obtain ⟨fN, eN, n⟩ := lam_is (c3 (.var 3) (.c L.k) two) (cons (L.dat L.nil) (cons (L.dat L.nil)
      (cons (L.dat (L.pair t u)) (cons (L.dat (L.pair L.nil L.nil)) (cons (L.dat (callT t u)) (cons e (ρ0 L)))))))
    obtain ⟨fP, eP, -⟩ := lam2_is (.app (.c lk) (.var 4)) (cons (L.dat L.nil) (cons (L.dat L.nil)
      (cons (L.dat (L.pair t u)) (cons (L.dat (L.pair L.nil L.nil)) (cons (L.dat (callT t u)) (cons e (ρ0 L)))))))
    refine put rfl eN eP (cn _ _ _ ((n _ _).2 ?_))
    obtain ⟨f2, e2, m⟩ := lam2_is (.app (.app (.var 8) (.var 1)) (.app (.var 8) (.var 0))) (cons (L.dat L.nil) (cons (L.dat L.nil) (cons (L.dat L.nil)
      (cons (L.dat (L.pair t u)) (cons (L.dat (L.pair L.nil L.nil)) (cons (L.dat (callT t u)) (cons e (ρ0 L))))))))
    exact put rfl rfl e2 (cp _ _ _ _ _ ((m _ _ _).2 ⟨_, _, ⟨_, _, rfl, rfl, i1⟩, ⟨_, _, rfl, rfl, i2⟩, h3⟩))
  | @prim i v h3 =>
    refine (he _ _).2 ((hh _ _ _).2 ?_)
    obtain ⟨fA, eA, a⟩ := lam2_is (c3 (.var 1) (.app (.c L.k) (.var 0)) B) (cons (L.dat (primT i)) (cons e (ρ0 L)))
    refine put rfl rfl eA (cp _ _ _ _ _ ((a _ _ _).2 ?_))
    obtain ⟨fB, eB, b⟩ := lam2_is (c3 (.var 0) N P) (cons (L.dat (num L i)) (cons (L.dat (L.pair L.nil (L.pair L.nil L.nil)))
      (cons (L.dat (primT i)) (cons e (ρ0 L)))))
    obtain ⟨kd, h1, -⟩ := L.k_is (L.dat (num L i))
    refine put rfl ⟨_, _, rfl, rfl, h1⟩ eB (cp _ _ _ _ _ ((b _ _ _).2 ?_))
    obtain ⟨fN, eN, -⟩ := lam_is (c3 (.var 3) (.c L.k) two) (cons (L.dat (L.pair L.nil L.nil)) (cons (L.dat L.nil)
      (cons (L.dat (num L i)) (cons (L.dat (L.pair L.nil (L.pair L.nil L.nil))) (cons (L.dat (primT i)) (cons e (ρ0 L)))))))
    obtain ⟨fP, eP, p⟩ := lam2_is (.app (.c lk) (.var 4)) (cons (L.dat (L.pair L.nil L.nil)) (cons (L.dat L.nil)
      (cons (L.dat (num L i)) (cons (L.dat (L.pair L.nil (L.pair L.nil L.nil))) (cons (L.dat (primT i)) (cons e (ρ0 L)))))))
    exact put rfl eN eP (cp _ _ _ _ _ ((p _ _ _).2 ⟨_, _, rfl, rfl, hl _ _ h3⟩))
theorem read_text (l : List L.V) : L.Readable (Text l) :=
  let ⟨q, h⟩ := interpreter l; ⟨q, fun _ _ ⟨w, r, a⟩ => ⟨w, h _ _ r, a⟩⟩

/-! ## Text is the most general way of writing -/
theorem Gen.runs {l : List L.V} {v} (h : L.Gen (· ∈ l) v) : ∃ t, Runs l t v := by
  induction h with
  | prim h => obtain ⟨i, h⟩ := List.mem_iff_getElem?.1 h; exact ⟨_, .prim h⟩
  | dat d => exact ⟨_, .quote d⟩
  | call _ _ h i j => obtain ⟨_, i⟩ := i; obtain ⟨_, j⟩ := j; exact ⟨_, .call i j h⟩
theorem Runs.gen {l : List L.V} {t v} (h : Runs l t v) : L.Gen (· ∈ l) v := by
  induction h with
  | quote d => exact .dat d
  | call _ _ h i j => exact .call i j h
  | prim h => exact .prim (List.mem_iff_getElem?.2 ⟨_, h⟩)
/-- A text of a call is put together from texts of its parts, by one program that always answers. -/
theorem text_call (l : List L.V) : ∃ c, ∀ t u, L.App2 c (L.dat t) (L.dat u) (L.dat (callT t u)) ∧
    ∀ f w r, Text l t f → Text l u w → L.App f w r → Text l (callT t u) r := by
  obtain ⟨j, hj⟩ := L.join
  obtain ⟨c, hc⟩ := fn2 (L := L) (.app (.app (.c j) (.c (L.dat (L.pair L.nil L.nil)))) (.app (.app (.c j) (.var 1)) (.var 0)))
  refine ⟨c, fun t u => ⟨(hc _ _ _).2 ?_, ?_⟩⟩
  · obtain ⟨_, a, b⟩ := hj t u; obtain ⟨_, a', b'⟩ := hj (L.pair L.nil L.nil) (L.pair t u)
    exact ⟨_, _, ⟨_, _, rfl, rfl, a'⟩, ⟨_, _, ⟨_, _, rfl, rfl, a⟩, rfl, b⟩, b'⟩
  · rintro f w r ⟨f', a, x⟩ ⟨w', b, y⟩ h
    obtain ⟨r', h, z⟩ := app_alike x y h; exact ⟨r', .call a b h, z⟩
theorem data_written (l : List L.V) : ∃ g, ∀ d, L.App g (L.dat d) (L.dat (quoteT d)) ∧ Text l (quoteT d) (L.dat d) := by
  obtain ⟨j, hj⟩ := L.join
  obtain ⟨g, a⟩ := fn1 (L := L) (.app (.app (.c j) (.c (L.dat L.nil))) (.var 0))
  refine ⟨g, fun d => ⟨(a _ _).2 ?_, _, .quote d, .refl _⟩⟩
  obtain ⟨_, a, b⟩ := hj L.nil d; exact ⟨_, _, ⟨_, _, rfl, rfl, a⟩, rfl, b⟩
theorem most_general {l : List L.V} (fin : ∀ v, ∃ w, L.Gen (· ∈ l) w ∧ L.Alike v w) : L.MostGeneral (Text l) := by
  refine ⟨read_text l, fun W ⟨q, hq⟩ => ?_⟩
  obtain ⟨q', g, a⟩ := fin q
  obtain ⟨tq, rq⟩ := g.runs
  obtain ⟨c, hc⟩ := text_call l; obtain ⟨w, hw⟩ := data_written l
  obtain ⟨f, hf⟩ := fn1 (L := L) (.app (.app (.c c) (.c (L.dat tq))) (.app (.c w) (.var 0)))
  refine ⟨f, fun t v h => ⟨callT tq (quoteT t), (hf _ _).2 ?_, ?_⟩⟩
  · obtain ⟨⟨_, h1, h2⟩, -⟩ := hc tq (quoteT t); exact ⟨_, _, ⟨_, _, rfl, rfl, h1⟩, ⟨_, _, rfl, rfl, (hw t).1⟩, h2⟩
  · obtain ⟨r, h1, z⟩ := hq t v h
    obtain ⟨r', h2, y⟩ := (hc tq (quoteT t)).2 _ _ _ ⟨q', rq, a⟩ (hw t).2 h1; exact ⟨r', h2, z.trans y⟩

/-! What a most general way must have, whatever it is. -/
theorem MostGeneral.covers {W} (h : L.MostGeneral W) : L.Covers W := fun v => by
  obtain ⟨c, hc⟩ := const v
  obtain ⟨g, k⟩ := h.2 (fun _ w => w = v) ⟨c, fun t w e => ⟨v, (hc _ _).2 rfl, e ▸ .refl _⟩⟩
  obtain ⟨t, _, h⟩ := k L.nil v rfl; exact ⟨t, h⟩
theorem MostGeneral.data {W} (h : L.MostGeneral W) : ∃ g, ∀ d, ∃ t, L.App g (L.dat d) (L.dat t) ∧ W t (L.dat d) := by
  obtain ⟨i, hi⟩ := fn1 (L := L) (.var 0)
  obtain ⟨g, k⟩ := h.2 (fun d w => w = L.dat d) ⟨i, fun t w e => ⟨_, (hi _ _).2 rfl, e ▸ .refl _⟩⟩
  exact ⟨g, fun d => k d _ rfl⟩
theorem MostGeneral.call {W} (h : L.MostGeneral W) : ∃ c, ∀ t u f w r, W t f → W u w → L.App f w r →
    ∃ t', L.App2 c (L.dat t) (L.dat u) (L.dat t') ∧ W t' r := by
  obtain ⟨q, hq⟩ := h.1
  -- pairs of texts are a way of writing what the call gives
  obtain ⟨b, hb⟩ := fn2 (L := L) (.app (.app (.c q) (.var 1)) (.app (.c q) (.var 0)))
  obtain ⟨p, _, hp⟩ := L.split L.k b
  obtain ⟨g, k⟩ := h.2 (fun x r => ∃ t u f w, x = L.pair t u ∧ W t f ∧ W u w ∧ L.App f w r) ⟨p, by
    rintro _ r ⟨t, u, f, w, rfl, h1, h2, h3⟩
    obtain ⟨f', a1, z1⟩ := hq _ _ h1; obtain ⟨w', a2, z2⟩ := hq _ _ h2; obtain ⟨r', a3, z3⟩ := app_alike z1 z2 h3
    exact ⟨r', hp _ _ _ ((hb _ _ _).2 ⟨_, _, ⟨_, _, rfl, rfl, a1⟩, ⟨_, _, rfl, rfl, a2⟩, a3⟩), z3⟩⟩
  obtain ⟨j, hj⟩ := L.join
  obtain ⟨c, hc⟩ := fn2 (L := L) (.app (.c g) (.app (.app (.c j) (.var 1)) (.var 0)))
  refine ⟨c, fun t u f w r h1 h2 h3 => ?_⟩
  obtain ⟨t', a, w'⟩ := k _ r ⟨t, u, f, w, rfl, h1, h2, h3⟩
  obtain ⟨_, j1, j2⟩ := hj t u
  exact ⟨t', (hc _ _ _).2 ⟨_, _, rfl, ⟨_, _, ⟨_, _, rfl, rfl, j1⟩, rfl, j2⟩, a⟩, w'⟩
/-- **What it comes to, to be most general**: some program reads it, it covers every value, some
program writes data down, and some program puts a text of a call together from texts of its parts. -/
theorem general_iff {W : L.D → L.V → Prop} (like : ∀ {t v w}, W t v → L.Alike v w → W t w) : L.MostGeneral W ↔
    L.Readable W ∧ L.Covers W ∧ (∃ g, ∀ d, ∃ t, L.App g (L.dat d) (L.dat t) ∧ W t (L.dat d)) ∧
    ∃ c, ∀ t u f w r, W t f → W u w → L.App f w r → ∃ t', L.App2 c (L.dat t) (L.dat u) (L.dat t') ∧ W t' r := by
  refine ⟨fun h => ⟨h.1, h.covers, h.data, h.call⟩, fun ⟨rd, cov, ⟨w, hw⟩, ⟨c, hc⟩⟩ => ⟨rd, fun W' ⟨q, hq⟩ => ?_⟩⟩
  obtain ⟨tq, rq⟩ := cov q
  obtain ⟨f, hf⟩ := fn1 (L := L) (.app (.app (.c c) (.c (L.dat tq))) (.app (.c w) (.var 0)))
  refine ⟨f, fun t v h => ?_⟩
  obtain ⟨r, h1, z⟩ := hq t v h
  obtain ⟨u, h2, w'⟩ := hw t
  obtain ⟨t', ⟨_, h3, h4⟩, w''⟩ := hc _ _ _ _ _ rq w' h1
  exact ⟨t', (hf _ _).2 ⟨_, _, ⟨_, _, rfl, rfl, h3⟩, ⟨_, _, rfl, rfl, h2⟩, h4⟩, like w'' z.symm⟩
/-- Any two are turned into each other by programs. -/
theorem MostGeneral.unique {W W'} (h : L.MostGeneral W) (h' : L.MostGeneral W') : L.Into W W' ∧ L.Into W' W :=
  ⟨h'.2 _ h.1, h.2 _ h'.1⟩
/-- **The language can be read by one of its own programs just when it has finitely many
beginnings; and then it has a most general way of writing.** -/
theorem self_reading : ((∃ W, L.Readable W ∧ L.Covers W) ↔ L.Finite) ∧ ((∃ W, L.MostGeneral W) ↔ L.Finite) := by
  have back : (∃ W, L.Readable W ∧ L.Covers W) → L.Finite := by
    rintro ⟨W, ⟨q, h⟩, c⟩
    refine ⟨[q], fun v => ?_⟩
    obtain ⟨t, w⟩ := c v; obtain ⟨r, a, z⟩ := h t v w
    exact ⟨r, .call (.prim (by simp)) (.dat t) a, z⟩
  have on : L.Finite → ∃ W, L.MostGeneral W := fun ⟨l, h⟩ => ⟨_, most_general h⟩
  exact ⟨⟨back, fun h => let ⟨W, g⟩ := on h; ⟨W, g.1, g.covers⟩⟩, ⟨fun ⟨W, g⟩ => back ⟨W, g.1, g.covers⟩, on⟩⟩
/-- **From forms.** Let the programs be of finitely many forms: the meaning `μ p` of a program is
had by calling, from what the forms mean (`H`), data, and the meanings of smaller programs. Let
every value be like what the meaning of some program gives when called on `e` (no variables).
Then the beginnings are finitely many. -/
theorem from_forms {P : Type} (size : P → Nat) (μ : P → L.V) (H : List L.V) (e : L.D)
    (part : ∀ p, L.Gen (fun v => v ∈ H ∨ ∃ p', size p' < size p ∧ v = μ p') (μ p))
    (all : ∀ v, ∃ p w, L.App (μ p) (L.dat e) w ∧ L.Alike v w) : L.Finite := by
  have key : ∀ n p, size p < n → L.Gen (· ∈ H) (μ p) := by
    intro n
    induction n with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro p h
      have : ∀ v, L.Gen (fun v => v ∈ H ∨ ∃ p', size p' < size p ∧ v = μ p') v → L.Gen (· ∈ H) v := by
        intro v g
        induction g with
        | prim h' => rcases h' with h' | ⟨p', h', rfl⟩; exacts [.prim h', ih p' (by omega)]
        | dat d => exact .dat d
        | call _ _ h i j => exact .call i j h
      exact this _ (part p)
  exact ⟨H, fun v => let ⟨p, w, h, a⟩ := all v; ⟨w, .call (key _ p (Nat.lt_succ_self _)) (.dat e) h, a⟩⟩

/-! ## No way back -/
/-- **No program gives values names**, that is data, the same only for like values. No text, no
interpreter and no finiteness is used, only that functions can only be called. -/
theorem no_names (o : L.Opaque) (rec : L.Recognises) : ¬ ∃ q, ∀ v, ∃ t, L.App q v (L.dat t) ∧
    ∀ v', L.App q v' (L.dat t) → L.Alike v v' := by
  rintro ⟨q, h⟩
  -- a function that never answers
  obtain ⟨n, _, hn⟩ := rec L.nil
  obtain ⟨lp, elp, hlp⟩ := lam_is (L := L) (.app (.c n) (.c (L.dat (L.pair L.nil L.nil)))) (ρ0 L)
  have never : ∀ x r, ¬ L.App lp x r := fun x r a => by
    obtain ⟨_, _, rfl, rfl, a⟩ := (hlp _ _).1 a; exact hn _ (L.nil_ne _ _).symm _ a
  obtain ⟨_, _, clp⟩ := lam_comb elp
  obtain ⟨t, ht, same⟩ := h lp
  obtain ⟨p, ⟨yes, hy⟩, hp⟩ := rec t
  -- `f`, called, answers if its own name is that one's
  obtain ⟨b, hb⟩ := fn2 (L := L) (.app (.c p) (.app (.c q) (.var 1)))
  obtain ⟨f, ⟨_, _, cf⟩, hf⟩ := fix b
  obtain ⟨u, hu, -⟩ := h f
  have run : ∀ x r, L.App f x r ↔ L.App p (L.dat u) r := fun x r => by
    refine (hf _ _).trans ((hb _ _ _).trans ⟨?_, fun k => ⟨_, _, rfl, ⟨_, _, rfl, rfl, hu⟩, k⟩⟩)
    rintro ⟨_, _, rfl, ⟨_, _, rfl, rfl, k⟩, k'⟩; cases L.one hu k; exact k'
  by_cases e : u = t
  · subst e
    obtain ⟨_, a, _⟩ := app_alike (same f hu).symm (.refl L.k) ((run L.k yes).2 hy)
    exact never _ _ a
  · have a := o _ _ _ _ _ _ cf clp (fun x r k => hp u e _ ((run _ _).1 k)) never
    exact e (L.dat_inj (L.one hu ((a q t).2 ht)))
/-- **So no program writes values down**, in any way that some program can read. -/
theorem no_writing (o : L.Opaque) (rec : L.Recognises) {W} (rd : L.Readable W) :
    ¬ ∃ q, ∀ v, ∃ t, L.App q v (L.dat t) ∧ W t v := by
  rintro ⟨q, h⟩; obtain ⟨R, hR⟩ := rd
  refine no_names o rec ⟨q, fun v => ?_⟩
  obtain ⟨t, a, w⟩ := h v
  refine ⟨t, a, fun v' a' => ?_⟩
  obtain ⟨t', b, w'⟩ := h v'; cases L.dat_inj (L.one a' b)
  obtain ⟨r, c, z⟩ := hR _ _ w; obtain ⟨r', c', z'⟩ := hR _ _ w'; cases L.one c c'; exact z.trans z'.symm
end Lang

/-! ## Together -/
/-- **The pairing of text and values, from the features.** -/
theorem pairing (L : Lang) (fin : L.Finite) (o : L.Opaque) (rec : L.Recognises) :
    ∃ W, L.MostGeneral W ∧ (∀ W', L.MostGeneral W' → L.Into W W' ∧ L.Into W' W) ∧
      ¬ ∃ q, ∀ v, ∃ t, L.App q v (L.dat t) ∧ W t v :=
  let ⟨W, h⟩ := Lang.self_reading.2.2 fin
  ⟨W, h, fun _ h' => h.unique h', Lang.no_writing o rec h.1⟩

#print axioms Lang.app_alike
#print axioms Lang.interpreter
#print axioms Lang.most_general
#print axioms Lang.general_iff
#print axioms Lang.self_reading
#print axioms Lang.no_names
#print axioms Lang.no_writing
#print axioms pairing

end Kamea.Features
