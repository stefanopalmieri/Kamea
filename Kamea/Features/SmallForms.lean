import Kamea.Features.Small

/-!
# The six forms, form by form
Here the interpreter that is there is not used. Each form of the six is given a meaning in the
language: what the whole gives for a list of variables, had from what the parts give.
-/

namespace Kamea.Features

namespace SmallForms
open Kamea.Small
def bVar0 : Prog := .split (.var 0) stuck (.var 1)
def bOut : Prog := .app (.var 1) (.split (.var 0) stuck (.var 0))
def bFn : Prog := .app (.var 2) (.cons (.var 0) (.var 1))
def bApp : Prog := .app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))
def bCons : Prog := .cons (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))
def bSplit : Prog := .split (.app (.var 3) (.var 0)) (.app (.var 2) (.var 0)) (.app (.var 3) (.cons (.var 0) (.cons (.var 1) (.var 2))))
/-- What a program means: the body, and what it keeps, which is what its parts mean. -/
def meanVar : Nat → Prog × Env
  | 0 => (bVar0, .nil)
  | n+1 => (bOut, .cons (.fn (meanVar n).1 (meanVar n).2) .nil)
@[inherit_doc meanVar] def mean : Prog → Prog × Env
  | .nil => (.nil, .nil)
  | .var n => meanVar n
  | .lam b => (.lam bFn, .cons (.fn (mean b).1 (mean b).2) .nil)
  | .app f x => (bApp, .cons (.fn (mean x).1 (mean x).2) (.cons (.fn (mean f).1 (mean f).2) .nil))
  | .cons a b => (bCons, .cons (.fn (mean b).1 (mean b).2) (.cons (.fn (mean a).1 (mean a).2) .nil))
  | .split c n p => (bSplit, .cons (.fn (mean p).1 (mean p).2) (.cons (.fn (mean n).1 (mean n).2) (.cons (.fn (mean c).1 (mean c).2) .nil)))
def meanV (p : Prog) : Val := .fn (mean p).1 (mean p).2
def fnV (b : Prog) (u : Val) : Val := .fn bFn (.cons u (.cons (meanV b) .nil))
def X (n : Nat) (p : Prog) (u o : Val) : Prop := HE n (.cons u (mean p).2) (mean p).1 o
theorem X.mono {n m : Nat} (h : n ≤ m) {d u o} (q : X n d u o) : X m d u o := HE_mono h q
section
variable {n : Nat} {a b c p : Prog} {u v w o x y : Val} {i : Nat}
theorem x_nil : X (n+1) .nil u o ↔ o = .nil := Iff.rfl
theorem x_here : X (n+1) (.var 0) (.pair v w) o ↔ o = v := by
  simp [X, HE, mean, meanVar, bVar0, he, Env.get, stuck, eq_comm]
theorem x_out : X (n+1) (.var (i+1)) (.pair v w) o ↔ X n (.var i) w o := by
  simp [X, HE, mean, meanVar, bOut, he, Env.get, stuck]
theorem x_lam : X (n+1) (.lam b) u o ↔ o = fnV b u := Iff.rfl
theorem x_app : X (n+1) (.app a b) u o ↔ ∃ g σ, X n a u (.fn g σ) ∧ ∃ w, X n b u w ∧ HE n (.cons w σ) g o := by
  simp [X, HE, mean, bApp, he, Env.get]
theorem x_cons : X (n+1) (.cons a b) u o ↔ ∃ x y, X n a u x ∧ X n b u y ∧ o = .pair x y := by
  simp [X, HE, mean, bCons, he, Env.get]
theorem x_split : X (n+1) (.split c a b) u o ↔ (X n c u .nil ∧ X n a u o) ∨
    ∃ x y, X n c u (.pair x y) ∧ X n b (.pair y (.pair x u)) o := by
  simp [X, HE, mean, bSplit, he, Env.get]
theorem x_fn {g σ} (e : fnV b u = .fn g σ) : HE (n+1) (.cons w σ) g o ↔ X n b (.pair w u) o := by
  cases e; simp [X, HE, bFn, he, Env.get, meanV]
end
mutual
/-- The second may stand where the first does: it is the same, or it is made of what stands for its
parts, or it is what the forms give for it. Of the variables a function keeps, only those
it can name matter. -/
inductive S : Val → Val → Prop
  | nil : S .nil .nil
  | pair {x y x' y'} : S x x' → S y y' → S (.pair x y) (.pair x' y')
  | same {k b ρ ρ'} : SE k ρ ρ' → closedAt (k+1) b → S (.fn b ρ) (.fn b ρ')
  | read {k b ρ u} : SL k ρ u → closedAt (k+1) b → S (.fn b ρ) (fnV b u)
/-- So for the first `k` variables. -/
inductive SE : Nat → Env → Env → Prop
  | zero {ρ ρ'} : SE 0 ρ ρ'
  | cons {k v w ρ ρ'} : S v w → SE k ρ ρ' → SE (k+1) (.cons v ρ) (.cons w ρ')
/-- The same, where the second are in a list. -/
inductive SL : Nat → Env → Val → Prop
  | zero {ρ u} : SL 0 ρ u
  | cons {k v w ρ u} : S v w → SL k ρ u → SL (k+1) (.cons v ρ) (.pair w u)
end
theorem SE.get : ∀ {k ρ ρ'} (i : Nat), SE k ρ ρ' → i < k → ∃ v w, ρ.get i = some v ∧ ρ'.get i = some w ∧ S v w
  | _, _, _, 0, .cons a _, _ => ⟨_, _, rfl, rfl, a⟩
  | _, _, _, i+1, .cons _ b, h => SE.get i b (Nat.lt_of_succ_lt_succ h)
theorem SL.get : ∀ {k ρ u} (i : Nat), SL k ρ u → i < k →
    ∃ v w, ρ.get i = some v ∧ S v w ∧ ∀ n o, X (n+i+1) (.var i) u o ↔ o = w
  | _, _, _, 0, .cons a _, _ => ⟨_, _, rfl, a, fun _ _ => x_here⟩
  | _, _, _, i+1, .cons _ b, h => by
    obtain ⟨v, w, e, r, q⟩ := SL.get i b (Nat.lt_of_succ_lt_succ h)
    exact ⟨v, w, e, r, fun n o => by exact x_out.trans (q n o)⟩

/-- What a program comes to, it comes to with the others in place, run or read. -/
theorem S.go {ρ p r} (h : Ev ρ p r) : ∀ {k}, closedAt k p →
    (∀ {ρ'}, SE k ρ ρ' → ∃ r', Ev ρ' p r' ∧ S r r') ∧
    (∀ {u}, SL k ρ u → ∃ n r', X n p u r' ∧ S r r') := by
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
    (∀ p {k ρ u r'}, closedAt k p → SL k ρ u → X n p u r' → ∃ r, Ev ρ p r ∧ S r r') := by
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

theorem S.alike {v w} (s : S v w) : Values.Alike v w := by
  have q : SE 1 (.cons v .nil) (.cons w .nil) := .cons s .zero
  refine ⟨fun P d c => ⟨fun h => ?_, fun h => ?_⟩, fun P c => ⟨fun ⟨r, h⟩ => ?_, fun ⟨r, h⟩ => ?_⟩⟩
  · obtain ⟨r', a, t⟩ := (S.go h c).1 q; rwa [(t.data_iff d).1 rfl] at a
  · obtain ⟨n, h⟩ := h.he; obtain ⟨r, a, t⟩ := (S.back _).1 P c q h; rwa [(t.data_iff d).2 rfl] at a
  · obtain ⟨r', a, _⟩ := (S.go h c).1 q; exact ⟨r', a⟩
  · obtain ⟨n, h⟩ := h.he; obtain ⟨r, a, _⟩ := (S.back _).1 P c q h; exact ⟨r, a⟩


/-! What the forms mean, each in the language. -/
theorem fn_made {b : Prog} (c : closedAt 1 b) : Values.Made (.fn b .nil) := ⟨.lam b, c, .lam⟩
def F (b : Prog) (c : closedAt 1 b) : small.V := ⟨.fn b .nil, fn_made c⟩
def hNil := F .nil trivial
def hHere := F bVar0 (by simp [bVar0, closedAt, stuck])
def hOut := F (.lam bOut) (by simp [bOut, closedAt, stuck])
def hLam := F (.lam (.lam bFn)) (by simp [bFn, closedAt])
def hApp := F (.lam (.lam bApp)) (by simp [bApp, closedAt])
def hCons := F (.lam (.lam bCons)) (by simp [bCons, closedAt])
def hSplit := F (.lam (.lam (.lam bSplit))) (by simp [bSplit, closedAt])
def forms : List small.V := [hNil, hHere, hOut, hLam, hApp, hCons, hSplit]
/-- One call more. -/
theorem step {b : Prog} {ρ : Env} {v : Val} (m : Values.Made (.fn (.lam b) ρ)) (k : Values.Made v) :
    ∃ m', small.App ⟨_, m⟩ ⟨v, k⟩ ⟨.fn b (.cons v ρ), m'⟩ :=
  have h : Values.App (.fn (.lam b) ρ) v (.fn b (.cons v ρ)) := ⟨_, _, rfl, .lam⟩
  ⟨sm_made m k h, h⟩
theorem var_made : ∀ n, Values.Made (meanV (.var n))
  | 0 => hHere.2
  | n+1 => (step hOut.2 (var_made n)).1
theorem mean_made : ∀ p, Values.Made (meanV p)
  | .nil => hNil.2
  | .var n => var_made n
  | .lam b => by
    have h : Values.App hLam.1 (meanV b) (.fn (.lam bFn) (.cons (meanV b) .nil)) := ⟨_, _, rfl, .lam⟩
    exact sm_made hLam.2 (mean_made b) h
  | .app f x => (step (step hApp.2 (mean_made f)).1 (mean_made x)).1
  | .cons a b => (step (step hCons.2 (mean_made a)).1 (mean_made b)).1
  | .split c n p => (step (step (step hSplit.2 (mean_made c)).1 (mean_made n)).1 (mean_made p)).1
def μ (p : Prog) : small.V := ⟨meanV p, mean_made p⟩
/-- **The beginnings are finitely many, by the forms alone**: seven meanings, one for each form
(two for variables), and no interpreter. -/
theorem finite_by_forms : small.Finite := by
  refine Lang.from_forms (L := small) (P := Prog) sizeOf μ forms Data.nil (fun p => ?_) (fun v => ?_)
  · have inn : ∀ {h}, h ∈ forms → small.Gen (fun v => v ∈ forms ∨ ∃ p', sizeOf p' < sizeOf p ∧ v = μ p') h := fun h => .prim (.inl h)
    have sub : ∀ p', sizeOf p' < sizeOf p → small.Gen (fun v => v ∈ forms ∨ ∃ p', sizeOf p' < sizeOf p ∧ v = μ p') (μ p') :=
      fun p' h => .prim (.inr ⟨p', h, rfl⟩)
    match p with
    | .nil => exact inn (h := hNil) (by simp [forms])
    | .var 0 => exact inn (h := hHere) (by simp [forms])
    | .var (n+1) => exact .call (inn (h := hOut) (by simp [forms])) (sub (.var n) (by simp)) (step hOut.2 (mean_made (.var n))).2
    | .lam b => exact .call (inn (h := hLam) (by simp [forms])) (sub b (by simp)) (step hLam.2 (mean_made b)).2
    | .app f x =>
      exact .call (.call (inn (h := hApp) (by simp [forms])) (sub f (by simp; omega)) (step hApp.2 (mean_made f)).2)
        (sub x (by simp; omega)) (step (step hApp.2 (mean_made f)).1 (mean_made x)).2
    | .cons f x =>
      exact .call (.call (inn (h := hCons) (by simp [forms])) (sub f (by simp; omega)) (step hCons.2 (mean_made f)).2)
        (sub x (by simp; omega)) (step (step hCons.2 (mean_made f)).1 (mean_made x)).2
    | .split c n p =>
      exact .call (.call (.call (inn (h := hSplit) (by simp [forms])) (sub c (by simp; omega)) (step hSplit.2 (mean_made c)).2)
        (sub n (by simp; omega)) (step (step hSplit.2 (mean_made c)).1 (mean_made n)).2)
        (sub p (by simp; omega)) (step (step (step hSplit.2 (mean_made c)).1 (mean_made n)).1 (mean_made p)).2
  · obtain ⟨p, c, h⟩ := v.2
    obtain ⟨n, w, k, s⟩ := (S.go h c).2 (u := .nil) .zero
    have a : Values.App (meanV p) .nil w := ⟨_, _, rfl, HE.ev n k⟩
    exact ⟨p, ⟨w, sm_made (mean_made p) (sm_dat .nil) a⟩, a, small_alike.2 s.alike⟩
end SmallForms

/-- The six forms have all three. -/
theorem small_has : small.Finite ∧ small.Opaque ∧ small.Recognises := ⟨SmallForms.finite_by_forms, small_opaque, small_recognises⟩

#print axioms SmallForms.finite_by_forms
#print axioms small_has

end Kamea.Features
