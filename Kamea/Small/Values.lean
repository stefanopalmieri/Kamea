import Kamea.Closed

/-! # The short interpreter is right about functions too
`Small/Basic.lean` shows that the interpreter gives the same data as the program it reads. Here
the program may come to anything. What the interpreter gives for a function is another function;
`interp_alike` says that no program can tell the two apart. -/
namespace Kamea.Small.Values

mutual
/-- The second may stand where the first does: it is the same, or it is made of what stands for its
parts, or it is what the interpreter gives for it. Of the variables a function keeps, only those
it can name matter. -/
inductive S : Val → Val → Prop
  | nil : S .nil .nil
  | pair {x y x' y'} : S x x' → S y y' → S (.pair x y) (.pair x' y')
  | same {k b ρ ρ'} : SE k ρ ρ' → closedAt (k+1) b → S (.fn b ρ) (.fn b ρ')
  | read {k b ρ u} : SL k ρ u → closedAt (k+1) b → S (.fn b ρ) (fnV (rep b).toVal u)
/-- So for the first `k` variables. -/
inductive SE : Nat → Env → Env → Prop
  | zero {ρ ρ'} : SE 0 ρ ρ'
  | cons {k v w ρ ρ'} : S v w → SE k ρ ρ' → SE (k+1) (.cons v ρ) (.cons w ρ')
/-- The same, where the second are in the interpreter's list. -/
inductive SL : Nat → Env → Val → Prop
  | zero {ρ u} : SL 0 ρ u
  | cons {k v w ρ u} : S v w → SL k ρ u → SL (k+1) (.cons v ρ) (.pair w u)
end
theorem SE.get : ∀ {k ρ ρ'} (i : Nat), SE k ρ ρ' → i < k → ∃ v w, ρ.get i = some v ∧ ρ'.get i = some w ∧ S v w
  | _, _, _, 0, .cons a _, _ => ⟨_, _, rfl, rfl, a⟩
  | _, _, _, i+1, .cons _ b, h => SE.get i b (Nat.lt_of_succ_lt_succ h)
theorem SL.get : ∀ {k ρ u} (i : Nat), SL k ρ u → i < k →
    ∃ v w, ρ.get i = some v ∧ S v w ∧ ∀ n o, X (n+i+1) (repVar i).toVal u o ↔ o = w
  | _, _, _, 0, .cons a _, _ => ⟨_, _, rfl, a, fun _ _ => x_here⟩
  | _, _, _, i+1, .cons _ b, h => by
    obtain ⟨v, w, e, r, q⟩ := SL.get i b (Nat.lt_of_succ_lt_succ h)
    exact ⟨v, w, e, r, fun n o => by cases i <;> exact x_out.trans (q n o)⟩

/-- What a program comes to, it comes to with the others in place, run or read. -/
theorem S.go {ρ p r} (h : Ev ρ p r) : ∀ {k}, closedAt k p →
    (∀ {ρ'}, SE k ρ ρ' → ∃ r', Ev ρ' p r' ∧ S r r') ∧
    (∀ {u}, SL k ρ u → ∃ n r', X n (rep p).toVal u r' ∧ S r r') := by
  induction h with
  | @var ρ i v e =>
    intro k c
    constructor
    · intro ρ' q; obtain ⟨v', w, a, b, s⟩ := q.get i c; cases e.symm.trans a; exact ⟨w, .var b, s⟩
    · intro u q; obtain ⟨v', w, a, s, t⟩ := q.get i c; cases e.symm.trans a; exact ⟨_, w, (t 0 w).2 rfl, s⟩
  | lam => exact fun c => ⟨fun q => ⟨_, .lam, .same q c⟩, fun q => ⟨1, _, x_lam.2 rfl, .read q c⟩⟩
  | nil => exact fun _ => ⟨fun _ => ⟨_, .nil, .nil⟩, fun _ => ⟨1, _, x_nil.2 rfl, .nil⟩⟩
  | app _ _ _ i1 i2 i3 =>
    intro k c
    constructor
    · intro ρ' q
      obtain ⟨g, a, s⟩ := (i1 c.1).1 q; obtain ⟨w, b, t⟩ := (i2 c.2).1 q
      cases s with
      | same m d => obtain ⟨r', e, z⟩ := (i3 d).1 (.cons t m); exact ⟨r', .app a b e, z⟩
      | read m d =>
        obtain ⟨n, r', e, z⟩ := (i3 d).2 (.cons t m)
        exact ⟨r', .app a b (HE.ev _ ((x_fn rfl).2 e)), z⟩
    · intro u q
      obtain ⟨n1, g, a, s⟩ := (i1 c.1).2 q; obtain ⟨n2, w, b, t⟩ := (i2 c.2).2 q
      cases s with
      | same m d =>
        obtain ⟨r', e, z⟩ := (i3 d).1 (.cons t m); obtain ⟨n3, e⟩ := e.he
        exact ⟨n1+n2+n3+2, r', x_app.2 ⟨_, _, a.mono (by omega), w, b.mono (by omega), HE_mono (by omega) e⟩, z⟩
      | read m d =>
        obtain ⟨n3, r', e, z⟩ := (i3 d).2 (.cons t m)
        exact ⟨n1+n2+n3+2, r', x_app.2 ⟨_, _, a.mono (by omega), w, b.mono (by omega),
          (x_fn (n := n1+n2+n3) rfl).2 (e.mono (by omega))⟩, z⟩
  | cons _ _ i1 i2 =>
    intro k c
    constructor
    · intro ρ' q
      obtain ⟨x, a, s⟩ := (i1 c.1).1 q; obtain ⟨y, b, t⟩ := (i2 c.2).1 q; exact ⟨_, .cons a b, .pair s t⟩
    · intro u q
      obtain ⟨n1, x, a, s⟩ := (i1 c.1).2 q; obtain ⟨n2, y, b, t⟩ := (i2 c.2).2 q
      exact ⟨n1+n2+1, _, x_cons.2 ⟨x, y, a.mono (by omega), b.mono (by omega), rfl⟩, .pair s t⟩
  | none _ _ i1 i2 =>
    intro k c
    constructor
    · intro ρ' q
      obtain ⟨x, a, s⟩ := (i1 c.1).1 q; obtain ⟨y, b, t⟩ := (i2 c.2.1).1 q; cases s; exact ⟨_, .none a b, t⟩
    · intro u q
      obtain ⟨n1, x, a, s⟩ := (i1 c.1).2 q; obtain ⟨n2, y, b, t⟩ := (i2 c.2.1).2 q; cases s
      exact ⟨n1+n2+1, y, x_split.2 (.inl ⟨a.mono (by omega), b.mono (by omega)⟩), t⟩
  | some _ _ i1 i2 =>
    intro k c
    constructor
    · intro ρ' q
      obtain ⟨x, a, s⟩ := (i1 c.1).1 q
      cases s with | pair s1 s2 =>
      obtain ⟨y, b, t⟩ := (i2 c.2.2).1 (.cons s2 (.cons s1 q)); exact ⟨_, .some a b, t⟩
    · intro u q
      obtain ⟨n1, x, a, s⟩ := (i1 c.1).2 q
      cases s with | pair s1 s2 =>
      obtain ⟨n2, y, b, t⟩ := (i2 c.2.2).2 (.cons s2 (.cons s1 q))
      exact ⟨n1+n2+1, y, x_split.2 (.inr ⟨_, _, a.mono (by omega), b.mono (by omega)⟩), t⟩

/-- And back: with the others in place it comes to nothing else. -/
theorem S.back : ∀ n, (∀ p {k ρ ρ' r'}, closedAt k p → SE k ρ ρ' → HE n ρ' p r' → ∃ r, Ev ρ p r ∧ S r r') ∧
    (∀ p {k ρ u r'}, closedAt k p → SL k ρ u → X n (rep p).toVal u r' → ∃ r, Ev ρ p r ∧ S r r') := by
  intro n
  induction n using Nat.strongRecOn with | _ n ih =>
  cases n with
  | zero => exact ⟨fun _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ h => h.elim⟩
  | succ n =>
  -- the body of a function, called
  have call : ∀ {b ρ f g σ v w r'}, S (.fn b ρ) f → f = .fn g σ → S v w → HE n (.cons w σ) g r' →
      ∃ r, Ev (.cons v ρ) b r ∧ S r r' := by
    intro b ρ f g σ v w r' s e t h
    cases s with
    | same m d => cases e; exact (ih n (by omega)).1 _ d (.cons t m) h
    | read m d =>
      cases n with
      | zero => exact h.elim
      | succ n => exact (ih n (by omega)).2 _ d (.cons t m) ((x_fn e).1 h)
  constructor
  · intro p
    induction p with
    | var i =>
      intro k ρ ρ' r' c q h
      obtain ⟨v, w, a, b, s⟩ := q.get i c; cases b.symm.trans h; exact ⟨v, .var a, s⟩
    | lam b => rintro k ρ ρ' _ c q rfl; exact ⟨_, .lam, .same q c⟩
    | nil => rintro k ρ ρ' _ _ _ rfl; exact ⟨_, .nil, .nil⟩
    | app f x i1 i2 =>
      rintro k ρ ρ' r' c q ⟨g, σ, a, w, b, h⟩
      obtain ⟨vf, a, s⟩ := i1 c.1 q a; obtain ⟨vx, b, t⟩ := i2 c.2 q b
      generalize e : Val.fn g σ = f' at s
      cases s with
      | nil => cases e
      | pair => cases e
      | same m d => obtain ⟨r, h, z⟩ := call (.same m d) e.symm t h; exact ⟨r, .app a b h, z⟩
      | read m d => obtain ⟨r, h, z⟩ := call (.read m d) e.symm t h; exact ⟨r, .app a b h, z⟩
    | cons a b i1 i2 =>
      rintro k ρ ρ' _ c q ⟨x, y, a, b, rfl⟩
      obtain ⟨_, a, s⟩ := i1 c.1 q a; obtain ⟨_, b, t⟩ := i2 c.2 q b; exact ⟨_, .cons a b, .pair s t⟩
    | split d m p i1 i2 i3 =>
      rintro k ρ ρ' r' c q (⟨a, b⟩ | ⟨x, y, a, b⟩)
      · obtain ⟨v, a, s⟩ := i1 c.1 q a; obtain ⟨r, b, t⟩ := i2 c.2.1 q b
        generalize e : Val.nil = z at s
        cases s with
        | nil => exact ⟨r, .none a b, t⟩
        | _ => cases e
      · obtain ⟨v, a, s⟩ := i1 c.1 q a
        generalize e : Val.pair x y = z at s
        cases s with
        | pair s1 s2 => cases e; obtain ⟨r, b, t⟩ := i3 c.2.2 (.cons s2 (.cons s1 q)) b; exact ⟨r, .some a b, t⟩
        | _ => cases e
  · have ih' := (ih n (by omega)).2
    intro p k ρ u r' c q h
    cases p with
    | var i =>
      obtain ⟨v, w, a, s, t⟩ := q.get i c
      exact ⟨v, .var a, (t (n+1) r').1 (h.mono (by omega)) ▸ s⟩
    | lam b => exact ⟨_, .lam, x_lam.1 h ▸ .read q c⟩
    | nil => exact ⟨_, .nil, x_nil.1 h ▸ .nil⟩
    | app f x =>
      obtain ⟨g, σ, a, w, b, h⟩ := x_app.1 h
      obtain ⟨vf, a, s⟩ := ih' f c.1 q a; obtain ⟨vx, b, t⟩ := ih' x c.2 q b
      generalize e : Val.fn g σ = f' at s
      cases s with
      | nil => cases e
      | pair => cases e
      | same m d => obtain ⟨r, h, z⟩ := call (.same m d) e.symm t h; exact ⟨r, .app a b h, z⟩
      | read m d => obtain ⟨r, h, z⟩ := call (.read m d) e.symm t h; exact ⟨r, .app a b h, z⟩
    | cons a b =>
      obtain ⟨x, y, h1, h2, rfl⟩ := x_cons.1 h
      obtain ⟨_, a, s⟩ := ih' a c.1 q h1; obtain ⟨_, b, t⟩ := ih' b c.2 q h2; exact ⟨_, .cons a b, .pair s t⟩
    | split d m p =>
      rcases x_split.1 h with ⟨h1, h2⟩ | ⟨x, y, h1, h2⟩
      · obtain ⟨v, a, s⟩ := ih' d c.1 q h1; obtain ⟨r, b, t⟩ := ih' m c.2.1 q h2
        generalize e : Val.nil = z at s
        cases s with
        | nil => exact ⟨r, .none a b, t⟩
        | _ => cases e
      · obtain ⟨v, a, s⟩ := ih' d c.1 q h1
        generalize e : Val.pair x y = z at s
        cases s with
        | pair s1 s2 => cases e; obtain ⟨r, b, t⟩ := ih' p c.2.2 (.cons s2 (.cons s1 q)) h2; exact ⟨r, .some a b, t⟩
        | _ => cases e

theorem S.data_iff {v w} (s : S v w) : ∀ d : Data, v = d.toVal ↔ w = d.toVal := by
  intro d
  induction d generalizing v w with
  | nil => cases s <;> simp [Data.toVal, fnV]
  | pair x y i j =>
    cases s with
    | pair a b => simp [Data.toVal, i a, j b]
    | _ => simp [Data.toVal, fnV]

/-- No program can tell the two apart: given either, it shows the same data, and comes to an end
with both or with neither. -/
structure Alike (v w : Val) : Prop where
  shows : ∀ (P : Prog) (d : Data), closedAt 1 P → (Ev (.cons v .nil) P d.toVal ↔ Ev (.cons w .nil) P d.toVal)
  ends : ∀ P : Prog, closedAt 1 P → ((∃ r, Ev (.cons v .nil) P r) ↔ ∃ r, Ev (.cons w .nil) P r)
theorem Alike.refl (v : Val) : Alike v v := ⟨fun _ _ _ => .rfl, fun _ _ => .rfl⟩
theorem Alike.symm {v w} (h : Alike v w) : Alike w v := ⟨fun P d c => (h.1 P d c).symm, fun P c => (h.2 P c).symm⟩
theorem Alike.trans {u v w} (h : Alike u v) (k : Alike v w) : Alike u w :=
  ⟨fun P d c => (h.1 P d c).trans (k.1 P d c), fun P c => (h.2 P c).trans (k.2 P c)⟩
theorem S.alike {v w} (s : S v w) : Alike v w := by
  have q : SE 1 (.cons v .nil) (.cons w .nil) := .cons s .zero
  refine ⟨fun P d c => ⟨fun h => ?_, fun h => ?_⟩, fun P c => ⟨fun ⟨r, h⟩ => ?_, fun ⟨r, h⟩ => ?_⟩⟩
  · obtain ⟨r', a, t⟩ := (S.go h c).1 q; rwa [(t.data_iff d).1 rfl] at a
  · obtain ⟨n, h⟩ := h.he; obtain ⟨r, a, t⟩ := (S.back _).1 P c q h; rwa [(t.data_iff d).2 rfl] at a
  · obtain ⟨r', a, _⟩ := (S.go h c).1 q; exact ⟨r', a⟩
  · obtain ⟨n, h⟩ := h.he; obtain ⟨r, a, _⟩ := (S.back _).1 P c q h; exact ⟨r, a⟩

/-- **The interpreter is right about every closed program, whatever it comes to.** It comes to an
end when the program does, and no program can tell what it gives from what the program gives. -/
theorem interp_alike {p : Prog} (c : closedAt 0 p) :
    (∀ v, Ev .nil p v → ∃ w, Ev .nil (interp p) w ∧ Alike v w) ∧
    (∀ w, Ev .nil (interp p) w → ∃ v, Ev .nil p v ∧ Alike v w) := by
  constructor
  · intro v h; obtain ⟨n, w, a, s⟩ := (S.go h c).2 (u := .nil) .zero; exact ⟨w, interp_X.2 ⟨n, a⟩, s.alike⟩
  · intro w h; obtain ⟨n, h⟩ := interp_X.1 h; obtain ⟨v, a, s⟩ := (S.back n).2 p c .zero h; exact ⟨v, a, s.alike⟩
/-- And so to any height. -/
theorem tower_alike {p : Prog} (c : closedAt 0 p) : ∀ n,
    (∀ v, Ev .nil p v → ∃ w, Ev .nil (tower n p) w ∧ Alike v w) ∧
    (∀ w, Ev .nil (tower n p) w → ∃ v, Ev .nil p v ∧ Alike v w)
  | 0 => ⟨fun v h => ⟨v, h, .refl v⟩, fun w h => ⟨w, h, .refl w⟩⟩
  | n+1 => by
    have c' : closedAt 0 (tower n p) := by cases n with | zero => exact c | succ n => exact interp_closed _
    obtain ⟨a, b⟩ := tower_alike c n; obtain ⟨a', b'⟩ := interp_alike c'
    constructor
    · intro v h; obtain ⟨w, h, s⟩ := a v h; obtain ⟨x, h, t⟩ := a' w h; exact ⟨x, h, s.trans t⟩
    · intro x h; obtain ⟨w, h, t⟩ := b' x h; obtain ⟨v, h, s⟩ := b w h; exact ⟨v, h, s.trans t⟩


/-! ## Text and values
Two worlds: programs as text, which is data, and what they come to, where two values that no
program can tell apart are not told apart. -/
/-- Calling `f` on `w` gives `r`. -/
def App (f w r : Val) : Prop := ∃ b σ, f = .fn b σ ∧ Ev (.cons w σ) b r
theorem App.one {f w r r'} (h : App f w r) (k : App f w r') : r = r' := by
  obtain ⟨b, σ, rfl, h⟩ := h; obtain ⟨_, _, e, k⟩ := k; cases e; exact h.one k
/-- Some closed program comes to it. -/
def Made (v : Val) : Prop := ∃ p, closedAt 0 p ∧ Ev .nil p v
/-- `t` is the text of a closed program for `v`: one that comes to `v`, as far as programs can tell. -/
def Text (t : Data) (v : Val) : Prop := ∃ p w, t = rep p ∧ closedAt 0 p ∧ Ev .nil p w ∧ Alike v w

theorem Made.self {v} : Made v → S v v := by
  rintro ⟨p, c, h⟩; obtain ⟨w, k, s⟩ := (S.go h c).1 (ρ' := .nil) .zero; cases h.one k; exact s
theorem closed_any {p : Prog} (c : closedAt 0 p) {v} (h : Ev .nil p v) (ρ : Env) : ∃ w, Ev ρ p w ∧ S v w :=
  (S.go h c).1 .zero
theorem closed_back {p : Prog} (c : closedAt 0 p) {ρ w} (h : Ev ρ p w) : ∃ v, Ev .nil p v ∧ S v w := by
  obtain ⟨n, h⟩ := h.he; exact (S.back _).1 p c .zero h
/-- What is seen of a value does not hang on what stands after it. -/
theorem S.seen {v w} (s : S v w) (ρ : Env) {P : Prog} (c : closedAt 1 P) :
    (∀ d : Data, Ev (.cons v .nil) P d.toVal ↔ Ev (.cons w ρ) P d.toVal) ∧
    ((∃ r, Ev (.cons v .nil) P r) ↔ ∃ r, Ev (.cons w ρ) P r) := by
  have q : SE 1 (.cons v .nil) (.cons w ρ) := .cons s .zero
  refine ⟨fun d => ⟨fun h => ?_, fun h => ?_⟩, ⟨fun ⟨r, h⟩ => ?_, fun ⟨r, h⟩ => ?_⟩⟩
  · obtain ⟨r', a, t⟩ := (S.go h c).1 q; rwa [(t.data_iff d).1 rfl] at a
  · obtain ⟨n, h⟩ := h.he; obtain ⟨r, a, t⟩ := (S.back _).1 P c q h; rwa [(t.data_iff d).2 rfl] at a
  · obtain ⟨r', a, _⟩ := (S.go h c).1 q; exact ⟨r', a⟩
  · obtain ⟨n, h⟩ := h.he; obtain ⟨r, a, _⟩ := (S.back _).1 P c q h; exact ⟨r, a⟩
theorem Alike.data {v w} (a : Alike v w) (d : Data) : v = d.toVal ↔ w = d.toVal := by
  have h := a.1 (.var 0) d Nat.zero_lt_one
  constructor
  · rintro rfl; cases h.1 (.var rfl) with | var e => cases e; rfl
  · rintro rfl; cases h.2 (.var rfl) with | var e => cases e; rfl

theorem closed_up : ∀ {p : Prog} {j k}, j ≤ k → closedAt j p → closedAt k p := by
  intro p
  induction p with
  | nil => exact fun _ _ => trivial
  | var => exact fun h c => Nat.lt_of_lt_of_le c h
  | lam b i => exact fun h c => i (Nat.succ_le_succ h) c
  | app _ _ i j => exact fun h c => ⟨i h c.1, j h c.2⟩
  | cons _ _ i j => exact fun h c => ⟨i h c.1, j h c.2⟩
  | split _ _ _ i j l => exact fun h c => ⟨i h c.1, j h c.2.1, l (Nat.add_le_add_right h 2) c.2.2⟩
theorem Made.app {f w r} : Made f → Made w → App f w r → ∃ r', Made r' ∧ S r' r := by
  rintro ⟨p, c, h⟩ ⟨q, e, k⟩ ⟨b, σ, rfl, l⟩
  exact ⟨r, ⟨.app p q, ⟨c, e⟩, .app h k l⟩, Made.self ⟨.app p q, ⟨c, e⟩, .app h k l⟩⟩

/-- If a value can be had from `v` by a program with one variable, and `v'` is like `v`, then a like
value can be had from `v'`. -/
theorem thru {C : Prog} (c : closedAt 1 C) {v v' r} (a : Alike v v') (sv : S v v) (sv' : S v' v')
    (h : Ev (.cons v .nil) C r) : ∃ r', Ev (.cons v' .nil) C r' ∧ Alike r r' := by
  obtain ⟨r', h'⟩ := (a.2 C c).1 ⟨r, h⟩
  have self : ∀ {v r}, S v v → Ev (.cons v .nil) C r → S r r := by
    intro v r s h; obtain ⟨x, k, t⟩ := (S.go h c).1 (.cons s .zero); cases h.one k; exact t
  have s := self sv h; have s' := self sv' h'
  have join : ∀ {v r x} {P : Prog}, Ev (.cons v .nil) C r →
      (Ev (.cons v .nil) (.app (.lam P) C) x ↔ Ev (.cons r (.cons v .nil)) P x) := by
    intro v r x P h
    constructor
    · intro k; cases k with | app a b d => cases a; cases b.one h; exact d
    · exact fun k => .app .lam h k
  refine ⟨r', h', fun P d e => ?_, fun P e => ?_⟩
  · have q : closedAt 1 (.app (.lam P) C) := ⟨closed_up (by omega) e, c⟩
    exact ((s.seen _ e).1 d).trans ((join h).symm.trans ((a.1 _ d q).trans ((join h').trans ((s'.seen _ e).1 d).symm)))
  · have q : closedAt 1 (.app (.lam P) C) := ⟨closed_up (by omega) e, c⟩
    have j : ∀ {v r}, Ev (.cons v .nil) C r → ((∃ x, Ev (.cons v .nil) (.app (.lam P) C) x) ↔ ∃ x, Ev (.cons r (.cons v .nil)) P x) :=
      fun h => exists_congr fun _ => join h
    exact ((s.seen _ e).2).trans ((j h).symm.trans ((a.2 _ q).trans ((j h').trans ((s'.seen _ e).2).symm)))
theorem App.go {f f' w w' r} (s : S f f') (t : S w w') (h : App f w r) : ∃ r', App f' w' r' ∧ S r r' := by
  obtain ⟨b, σ, rfl, h⟩ := h
  cases s with
  | same m d => obtain ⟨r', e, z⟩ := (S.go h d).1 (.cons t m); exact ⟨r', ⟨_, _, rfl, e⟩, z⟩
  | read m d => obtain ⟨n, r', e, z⟩ := (S.go h d).2 (.cons t m); exact ⟨r', ⟨_, _, rfl, HE.ev _ ((x_fn rfl).2 e)⟩, z⟩
theorem App.back {f f' w w' r'} (s : S f f') (t : S w w') (h : App f' w' r') : ∃ r, App f w r ∧ S r r' := by
  obtain ⟨g, σ, e, h⟩ := h
  obtain ⟨n, h⟩ := h.he
  cases s with
  | nil => cases e
  | pair => cases e
  | same m d => cases e; obtain ⟨r, h, z⟩ := (S.back _).1 _ d (.cons t m) h; exact ⟨r, ⟨_, _, rfl, h⟩, z⟩
  | read m d => obtain ⟨r, h, z⟩ := (S.back _).2 _ d (.cons t m) ((x_fn e).1 h); exact ⟨r, ⟨_, _, rfl, h⟩, z⟩
/-- **Calls respect likeness**: like functions called on like values give like values, or neither
gives any. -/
theorem app_alike {f f' w w' r} (mf : Made f) (mf' : Made f') (mw : Made w) (mw' : Made w')
    (a : Alike f f') (b : Alike w w') (h : App f w r) : ∃ r', App f' w' r' ∧ Alike r r' := by
  -- first the function is changed, then what it is called on
  obtain ⟨r1, h1, a1⟩ : ∃ r', App f' w r' ∧ Alike r r' := by
    obtain ⟨q, cq, hq⟩ := id mw
    obtain ⟨w1, k1, s1⟩ := closed_any cq hq (.cons f .nil)
    obtain ⟨r1, ⟨g, σ, rfl, h1⟩, t1⟩ := h.go mf.self s1
    obtain ⟨r2, h2, a2⟩ := thru (C := .app (.var 0) q) ⟨Nat.zero_lt_one, closed_up (Nat.zero_le _) cq⟩ a mf.self mf'.self
      (.app (.var rfl) k1 h1)
    cases h2 with | app e1 e2 e3 =>
    cases e1 with | var e1 =>
    cases e1
    obtain ⟨w3, k3, s3⟩ := closed_back cq e2
    cases hq.one k3
    obtain ⟨r3, h3, t3⟩ := App.back mf'.self s3 ⟨_, _, rfl, e3⟩
    exact ⟨r3, h3, t1.alike.trans (a2.trans t3.alike.symm)⟩
  obtain ⟨r2, h2, a2⟩ : ∃ r', App f' w' r' ∧ Alike r1 r' := by
    obtain ⟨q, cq, hq⟩ := id mf'
    obtain ⟨g1, k1, s1⟩ := closed_any cq hq (.cons w .nil)
    obtain ⟨x1, ⟨g, σ, rfl, h1⟩, t1⟩ := h1.go s1 mw.self
    obtain ⟨x2, h2, a2⟩ := thru (C := .app q (.var 0)) ⟨closed_up (Nat.zero_le _) cq, Nat.zero_lt_one⟩ b mw.self mw'.self
      (.app k1 (.var rfl) h1)
    cases h2 with | app e1 e2 e3 =>
    cases e2 with | var e2 =>
    cases e2
    obtain ⟨g3, k3, s3⟩ := closed_back cq e1
    cases hq.one k3
    obtain ⟨x3, h3, t3⟩ := App.back s3 mw'.self ⟨_, _, rfl, e3⟩
    exact ⟨x3, h3, t1.alike.trans (a2.trans t3.alike.symm)⟩
  exact ⟨r2, h2, a1.trans a2⟩

/-- **The values can stand for any function put together from calls**: they have the two
combinators `K` and `S`, so they are a partial combinatory algebra. -/
def kP : Prog := .lam (.lam (.var 1))
def sP : Prog := .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))
theorem has_k : ∃ k, Made k ∧ ∀ x, ∃ kx, App k x kx ∧ ∀ y r, App kx y r ↔ r = x := by
  refine ⟨_, ⟨kP, by simp [kP, closedAt], .lam⟩, fun x => ⟨_, ⟨_, _, rfl, .lam⟩, fun y r => ⟨?_, ?_⟩⟩⟩
  · rintro ⟨b, σ, e, h⟩; cases e; cases h with | var e => cases e; rfl
  · rintro rfl; exact ⟨_, _, rfl, .var rfl⟩
theorem has_s : ∃ s, Made s ∧ ∀ f, ∃ sf, App s f sf ∧ ∀ g, ∃ sg, App sf g sg ∧
    ∀ x r, App sg x r ↔ ∃ a b, App f x a ∧ App g x b ∧ App a b r := by
  refine ⟨_, ⟨sP, by simp [sP, closedAt], .lam⟩, fun f => ⟨_, ⟨_, _, rfl, .lam⟩, fun g => ⟨_, ⟨_, _, rfl, .lam⟩, fun x r => ⟨?_, ?_⟩⟩⟩⟩
  · rintro ⟨b, σ, e, h⟩; cases e
    cases h with | app h1 h2 h3 =>
    cases h1 with | app a1 b1 c1 => cases h2 with | app a2 b2 c2 =>
    cases a1 with | var e1 => cases b1 with | var e2 => cases a2 with | var e3 => cases b2 with | var e4 =>
    cases e1; cases e2; cases e3; cases e4
    exact ⟨_, _, ⟨_, _, rfl, c1⟩, ⟨_, _, rfl, c2⟩, ⟨_, _, rfl, h3⟩⟩
  · rintro ⟨a, b, ⟨_, _, rfl, h1⟩, ⟨_, _, rfl, h2⟩, ⟨_, _, rfl, h3⟩⟩
    exact ⟨_, _, rfl, .app (.app (.var rfl) (.var rfl) h1) (.app (.var rfl) (.var rfl) h2) h3⟩

/-! ### From text to value -/
/-- The short interpreter, waiting for a text. -/
def reader : Prog := .app (.lam (.lam (.app (.app (.app (.var 1) (.var 1)) (.var 0)) .nil))) self
def readerV : Val := .fn (.app (.app (.app (.var 1) (.var 1)) (.var 0)) .nil) (.cons selfV .nil)
theorem reader_made : Made readerV :=
  ⟨reader, by simp [reader, self, body, lamB, call, closedAt], .app .lam .lam .lam⟩
theorem reader_X {t : Data} {r : Val} : App readerV t.toVal r ↔ ∃ n, X n t.toVal .nil r := by
  constructor
  · rintro ⟨_, _, e, h⟩
    cases e
    cases h with | app a b c => cases a with | app a1 b1 c1 => cases a1 with | app a2 b2 c2 =>
    cases a2 with | var e2 =>
    cases b2 with | var e3 =>
    cases b1 with | var e4 =>
    cases e2; cases e3; cases e4; cases b; cases c2; cases c1
    obtain ⟨n, h⟩ := c.he; exact ⟨n+1, h⟩
  · rintro ⟨n, h⟩
    exact ⟨_, _, rfl, .app (.app (.app (.var rfl) (.var rfl) .lam) (.var rfl) .lam) .nil (HE.ev n h)⟩
/-- **From text to value there is a program**: called on any text of a value, the interpreter gives
the value, as far as programs can tell. -/
theorem read_text {t v} (h : Text t v) : ∃ r, App readerV t.toVal r ∧ Alike v r := by
  obtain ⟨p, w, rfl, c, h, a⟩ := h
  obtain ⟨n, r, h, s⟩ := (S.go h c).2 (u := .nil) .zero; exact ⟨r, reader_X.2 ⟨n, h⟩, a.trans s.alike⟩
/-- And it gives nothing else. -/
theorem read_only {p r} (c : closedAt 0 p) (h : App readerV (rep p).toVal r) : ∃ v, Ev .nil p v ∧ Alike v r := by
  obtain ⟨n, h⟩ := reader_X.1 h; obtain ⟨v, h, s⟩ := (S.back n).2 p c .zero h; exact ⟨v, h, s.alike⟩

/-! ### None from value to text
The function that never answers lies below every value: what a program shows on it, it shows on all. -/
section
open Kamea.Closed.Small
def bot : Val := .fn Loop .nil
mutual
inductive Le : Val → Val → Prop
  | bot {ρ v} : Le (.fn Loop ρ) v
  | nil : Le .nil .nil
  | pair {x y x' y'} : Le x x' → Le y y' → Le (.pair x y) (.pair x' y')
  | fn {b ρ ρ'} : LeE ρ ρ' → Le (.fn b ρ) (.fn b ρ')
inductive LeE : Env → Env → Prop
  | nil : LeE .nil .nil
  | cons {v w ρ ρ'} : Le v w → LeE ρ ρ' → LeE (.cons v ρ) (.cons w ρ')
end
mutual
theorem Le.refl : ∀ v, Le v v
  | .nil => .nil | .pair x y => .pair (Le.refl x) (Le.refl y) | .fn _ ρ => .fn (LeE.refl ρ)
theorem LeE.refl : ∀ ρ, LeE ρ ρ
  | .nil => .nil | .cons v ρ => .cons (Le.refl v) (LeE.refl ρ)
end
theorem LeE.get : ∀ {ρ ρ'}, LeE ρ ρ' → ∀ {i v}, ρ.get i = some v → ∃ v', ρ'.get i = some v' ∧ Le v v'
  | _, _, .cons a _, 0, _, e => by cases e; exact ⟨_, rfl, a⟩
  | _, _, .cons _ b, _+1, _, e => LeE.get b e
theorem Le.go {ρ p r} (h : Ev ρ p r) : ∀ {ρ'}, LeE ρ ρ' → ∃ r', Ev ρ' p r' ∧ Le r r' := by
  induction h with
  | var e => intro ρ' k; obtain ⟨v, a, b⟩ := k.get e; exact ⟨v, .var a, b⟩
  | lam => exact fun k => ⟨_, .lam, .fn k⟩
  | nil => exact fun _ => ⟨_, .nil, .nil⟩
  | app _ _ h3 i1 i2 i3 =>
    intro ρ' k
    obtain ⟨f, a, l⟩ := i1 k; obtain ⟨w, b, m⟩ := i2 k
    generalize e : Val.fn _ _ = g at l
    cases l with
    | bot => cases e; exact (no_end h3).elim
    | fn q => cases e; obtain ⟨r, c, n⟩ := i3 (.cons m q); exact ⟨r, .app a b c, n⟩
    | _ => cases e
  | cons _ _ i1 i2 =>
    intro ρ' k; obtain ⟨x, a, l⟩ := i1 k; obtain ⟨y, b, m⟩ := i2 k; exact ⟨_, .cons a b, .pair l m⟩
  | none _ _ i1 i2 =>
    intro ρ' k; obtain ⟨x, a, l⟩ := i1 k; obtain ⟨y, b, m⟩ := i2 k
    generalize e : Val.nil = g at l
    cases l with
    | nil => exact ⟨y, .none a b, m⟩
    | _ => cases e
  | some _ _ i1 i2 =>
    intro ρ' k; obtain ⟨x, a, l⟩ := i1 k
    generalize e : Val.pair _ _ = g at l
    cases l with
    | pair s t => cases e; obtain ⟨y, b, m⟩ := i2 (.cons t (.cons s k)); exact ⟨y, .some a b, m⟩
    | _ => cases e
theorem Le.data : ∀ {d : Data} {v}, Le d.toVal v → v = d.toVal
  | .nil, _, h => by
    generalize e : Data.nil.toVal = g at h
    cases h with | nil => rfl | _ => cases e
  | .pair _ _, _, h => by
    generalize e : (Data.pair _ _).toVal = g at h
    cases h with | pair a b => cases e; rw [Le.data a, Le.data b] | _ => cases e
/-- **A function that gives data on every value gives the same on all of them.** -/
theorem all_the_same {q : Val} {d : Data} (h : App q bot d.toVal) (v : Val) : App q v d.toVal := by
  obtain ⟨b, σ, rfl, h⟩ := h; obtain ⟨r, a, l⟩ := Le.go h (.cons (.bot (v := v)) (LeE.refl σ))
  exact ⟨b, σ, rfl, l.data ▸ a⟩
/-- **So no program writes values down**: none gives, for every value, some text of it. -/
theorem no_writing : ¬ ∃ q, ∀ v, Made v → ∃ t : Data, App q v t.toVal ∧ Text t v := by
  rintro ⟨q, h⟩
  obtain ⟨t, a, x⟩ := h bot ⟨.lam Loop, by simp [Loop, closedAt], .lam⟩
  obtain ⟨t', a', x'⟩ := h .nil ⟨.nil, trivial, .nil⟩
  obtain ⟨r, k, l⟩ := read_text x
  have e := (all_the_same a .nil).one a'
  obtain ⟨r', k', l'⟩ := read_text x'
  rw [← e] at k'; cases k.one k'
  have := ((l.trans l'.symm).data .nil).2 rfl
  cases this
end

/-! ### What the two sides keep -/
/-- Data is written down by a program. -/
def writeB : Prog := .split (.var 0) .nil
  (.cons (text (tag 3)) (.cons (.app (.app (.var 3) (.var 3)) (.var 1)) (.app (.app (.var 3) (.var 3)) (.var 0))))
def writer : Prog := .app (.lam (.lam writeB)) (.lam (.lam writeB))
def writerV : Val := .fn writeB (.cons (.fn (.lam writeB) .nil) .nil)
theorem writer_closed : closedAt 0 writer := by simp [writer, writeB, closedAt, text_closed]
theorem writer_is (ρ : Env) : ∃ σ, Ev ρ writer (.fn writeB (.cons (.fn (.lam writeB) σ) σ)) := ⟨ρ, .app .lam .lam .lam⟩
theorem write_data (σ : Env) : ∀ d : Data, Ev (.cons d.toVal (.cons (.fn (.lam writeB) σ) σ)) writeB (rep (text d)).toVal
  | .nil => .none (.var rfl) .nil
  | .pair x y => .some (.var rfl) (.cons (text_is _ _)
      (.cons (.app (.app (.var rfl) (.var rfl) .lam) (.var rfl) (write_data σ x))
        (.app (.app (.var rfl) (.var rfl) .lam) (.var rfl) (write_data σ y))))
theorem data_written (d : Data) : App writerV d.toVal (rep (text d)).toVal ∧ Text (rep (text d)) d.toVal :=
  ⟨⟨_, _, rfl, write_data _ d⟩, _, _, rfl, text_closed _ _, text_is _ _, .refl _⟩
/-- A text of a call is put together from texts of its parts, without running anything. -/
theorem text_call {t u f w r} (mf : Made f) (mw : Made w) (a : Text t f) (b : Text u w) (h : App f w r) :
    Text (.pair (tag 2) (.pair t u)) r := by
  obtain ⟨p, f', rfl, c, k, a⟩ := a; obtain ⟨q, w', rfl, e, l, b⟩ := b
  obtain ⟨r', h, z⟩ := app_alike mf ⟨p, c, k⟩ mw ⟨q, e, l⟩ a b h
  obtain ⟨_, _, rfl, h⟩ := h
  exact ⟨.app p q, r', rfl, ⟨c, e⟩, .app k l h, z⟩
/-- Texts run on data give what calls on the value read from them give. -/
theorem run_text {p : Prog} (c : closedAt 0 p) (d d' : Data) :
    (∃ f, Ev .nil p f ∧ App f d.toVal d'.toVal) ↔ ∃ f, App readerV (rep p).toVal f ∧ App f d.toVal d'.toVal := by
  constructor
  · rintro ⟨f, h, k⟩
    obtain ⟨n, g, h, s⟩ := (S.go h c).2 (u := .nil) .zero
    obtain ⟨r, k, z⟩ := k.go s (Made.self ⟨text d, text_closed _ _, text_is _ _⟩)
    exact ⟨g, reader_X.2 ⟨n, h⟩, (z.data_iff d').1 rfl ▸ k⟩
  · rintro ⟨g, h, k⟩
    obtain ⟨n, h⟩ := reader_X.1 h; obtain ⟨f, h, s⟩ := (S.back n).2 p c .zero h
    obtain ⟨r, k, z⟩ := k.back s (Made.self ⟨text d, text_closed _ _, text_is _ _⟩)
    exact ⟨f, h, (z.data_iff d').2 rfl ▸ k⟩

/-- `q` reads `R`: called on what `R` writes for a value, it gives the value. -/
def Reads (q : Val) (R : Data → Val → Prop) : Prop := ∀ t v, R t v → ∃ r, App q t.toVal r ∧ Alike v r
/-- **Every way of writing values as data that some program can read goes over into text**, by a
program. So text is, up to such translation, the one most general way. -/
theorem most_general {q : Val} (m : Made q) {R : Data → Val → Prop} (h : Reads q R) :
    ∃ g, Made g ∧ ∀ t v, R t v → ∃ t' : Data, App g t.toVal t'.toVal ∧ Text t' v := by
  obtain ⟨p, c, k⟩ := m
  refine ⟨_, ⟨.lam (.cons (text (tag 2)) (.cons (text (rep p)) (.app writer (.var 0)))),
    ⟨text_closed _ _, text_closed _ _, closed_up (Nat.zero_le _) writer_closed, Nat.zero_lt_one⟩, .lam⟩, fun t v a => ?_⟩
  obtain ⟨r, ⟨b, σ, rfl, e⟩, z⟩ := h t v a
  exact ⟨rep (.app p (text t)), ⟨_, _, rfl, .cons (text_is _ _) (.cons (text_is _ _)
    (.app (.app .lam .lam .lam) (.var rfl) (write_data _ t)))⟩,
    _, _, rfl, ⟨c, text_closed _ _⟩, .app k (text_is _ _) e, z⟩
/-- Text is such a way. -/
theorem text_read : Reads readerV Text := fun _ _ => read_text

#print axioms interp_alike
#print axioms tower_alike
#print axioms app_alike
#print axioms has_s
#print axioms read_text
#print axioms no_writing
#print axioms text_call
#print axioms run_text
#print axioms most_general
end Kamea.Small.Values
