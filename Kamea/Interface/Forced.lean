import Kamea.Interface.SelfDescription

/-! # Which of the seven abilities must a reader have?
`Reads E δ`: the system `E`, shown a description `δ p` beside anything `x`, gives exactly
what the system `p` gives on `x`. `δ` may be ANY way of writing descriptions.
Six abilities are forced on every reader, whatever `δ` is. `keep` is not: a reader
without it exists. All of this is relative to the seven abilities as the menu, and to
built things being ordered pairs. -/
namespace Kamea.SelfDescription
open Built
variable {X : Type} [DecidableEq X]

def Reads (E : Rule X) (δ : Rule X → Built X) : Prop :=
  ∀ p x v, System E (two (δ p) x) v ↔ System p x v

/-- Does the rule use this ability anywhere? -/
def uses (m : Mark) : Rule X → Bool
  | .whole => m = .whole
  | .keep _ => m = .keep
  | .unite a b => m = .unite || uses m a || uses m b
  | .left a => m = .left || uses m a
  | .right a => m = .right || uses m a
  | .same a b c d => m = .same || uses m a || uses m b || uses m c || uses m d
  | .again a => m = .again || uses m a

omit [DecidableEq X] in
theorem mark_ne {m m' : Mark} (h : m ≠ m') : (mark m : Built X) ≠ mark m' := by
  simpa [mark] using h

/-! ## `whole` -/
theorem run_const {p : Rule X} : ∀ n e x y,
    uses .whole e = false → run p n e x = run p n e y := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro e x y he
    cases e <;> simp [uses] at he
    · rfl
    · simp only [run]; rw [ih _ x y he.1, ih _ x y he.2]
    · simp only [run]; rw [ih _ x y he]
    · simp only [run]; rw [ih _ x y he]
    · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he
      simp only [run]; rw [ih _ x y h1, ih _ x y h2, ih _ x y h3, ih _ x y h4]
    · simp only [run]; rw [ih _ x y he]

theorem whole_forced {E : Rule X} {δ} (h : Reads E δ) : uses .whole E = true := by
  by_contra q; simp only [Bool.not_eq_true] at q
  obtain ⟨n, h1⟩ := (h .whole (mark .left) _).2 r_whole
  have h2 := (h .whole (mark .right) _).2 r_whole
  rw [run_const n E _ (two (δ .whole) (mark .right)) q] at h1
  exact mark_ne (by decide) (one_result ⟨n, h1⟩ h2)

/-! ## `left` and `right` -/
/-- Alike to a system that can only look right. -/
inductive AlikeR : Built X → Built X → Prop
  | quale q : AlikeR (quale q) (quale q)
  | two {a b u v} : AlikeR u v → AlikeR (two a u) (two b v)
inductive AlikeL : Built X → Built X → Prop
  | quale q : AlikeL (quale q) (quale q)
  | two {a b u v} : AlikeL u v → AlikeL (two u a) (two v b)

omit [DecidableEq X] in
theorem AlikeR.rfl' : ∀ x : Built X, AlikeR x x
  | .quale q => .quale q | .two _ b => .two (AlikeR.rfl' b)
omit [DecidableEq X] in
theorem AlikeL.rfl' : ∀ x : Built X, AlikeL x x
  | .quale q => .quale q | .two a _ => .two (AlikeL.rfl' a)
theorem AlikeR.sq {a b c d : Built X} (h : AlikeR a b) (h' : AlikeR c d) :
    sameQuale a c = sameQuale b d := by cases h <;> cases h' <;> rfl
theorem AlikeL.sq {a b c d : Built X} (h : AlikeL a b) (h' : AlikeL c d) :
    sameQuale a c = sameQuale b d := by cases h <;> cases h' <;> rfl

theorem run_alikeR {p : Rule X} (hp : uses .left p = false) : ∀ n e x y v,
    uses .left e = false → AlikeR x y → run p n e x = some v →
    ∃ w, run p n e y = some w ∧ AlikeR v w := by
  intro n
  induction n with
  | zero => intro e x y v _ _ h; simp [run] at h
  | succ n ih =>
    intro e x y v he hxy h
    cases e <;> simp [uses] at he
    · simp only [run, Option.some.injEq] at h; subst h; exact ⟨y, rfl, hxy⟩
    · simp only [run, Option.some.injEq] at h; subst h; exact ⟨_, rfl, .rfl' _⟩
    · simp only [run, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, w, hw, rfl⟩ := h
      obtain ⟨u', hu', _⟩ := ih _ _ _ _ he.1 hxy hu
      obtain ⟨w', hw', r⟩ := ih _ _ _ _ he.2 hxy hw
      exact ⟨two u' w', by simp [run, hu', hw'], .two r⟩
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      obtain ⟨u', hu', r⟩ := ih _ _ _ _ he hxy hu
      cases r with
      | quale => simp at e
      | two r => simp only [Option.some.injEq] at e; subst e; exact ⟨_, by simp [run, hu'], r⟩
    · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, e⟩ := h
      obtain ⟨u', hu', r⟩ := ih _ _ _ _ h1 hxy hu
      obtain ⟨w', hw', r'⟩ := ih _ _ _ _ h2 hxy hw
      simp only [run, hu', hw', Option.bind_some, ← r.sq r']
      split at e <;> rename_i q <;> simp only [q, if_true, if_false, Bool.false_eq_true]
      · exact ih _ _ _ _ h3 hxy e
      · exact ih _ _ _ _ h4 hxy e
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      obtain ⟨u', hu', r⟩ := ih _ _ _ _ he hxy hu
      simp only [run, hu', Option.bind_some]
      exact ih _ _ _ _ hp r e

theorem run_alikeL {p : Rule X} (hp : uses .right p = false) : ∀ n e x y v,
    uses .right e = false → AlikeL x y → run p n e x = some v →
    ∃ w, run p n e y = some w ∧ AlikeL v w := by
  intro n
  induction n with
  | zero => intro e x y v _ _ h; simp [run] at h
  | succ n ih =>
    intro e x y v he hxy h
    cases e <;> simp [uses] at he
    · simp only [run, Option.some.injEq] at h; subst h; exact ⟨y, rfl, hxy⟩
    · simp only [run, Option.some.injEq] at h; subst h; exact ⟨_, rfl, .rfl' _⟩
    · simp only [run, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, w, hw, rfl⟩ := h
      obtain ⟨u', hu', r⟩ := ih _ _ _ _ he.1 hxy hu
      obtain ⟨w', hw', _⟩ := ih _ _ _ _ he.2 hxy hw
      exact ⟨two u' w', by simp [run, hu', hw'], .two r⟩
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      obtain ⟨u', hu', r⟩ := ih _ _ _ _ he hxy hu
      cases r with
      | quale => simp at e
      | two r => simp only [Option.some.injEq] at e; subst e; exact ⟨_, by simp [run, hu'], r⟩
    · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, e⟩ := h
      obtain ⟨u', hu', r⟩ := ih _ _ _ _ h1 hxy hu
      obtain ⟨w', hw', r'⟩ := ih _ _ _ _ h2 hxy hw
      simp only [run, hu', hw', Option.bind_some, ← r.sq r']
      split at e <;> rename_i q <;> simp only [q, if_true, if_false, Bool.false_eq_true]
      · exact ih _ _ _ _ h3 hxy e
      · exact ih _ _ _ _ h4 hxy e
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      obtain ⟨u', hu', r⟩ := ih _ _ _ _ he hxy hu
      simp only [run, hu', Option.bind_some]
      exact ih _ _ _ _ hp r e

/-- Without `left` the description is never opened. -/
theorem left_forced {E : Rule X} {δ} (h : Reads E δ) : uses .left E = true := by
  by_contra q; simp only [Bool.not_eq_true] at q
  obtain ⟨n, h1⟩ := (h (.keep (mark .left)) (mark .left) _).2 r_keep
  have h2 := (h (.keep (mark .right)) (mark .left) _).2 r_keep
  obtain ⟨w, hw, r⟩ := run_alikeR q n E _ (two (δ (.keep (mark .right))) (mark .left)) _ q
    (.two (.rfl' _)) h1
  cases one_result ⟨n, hw⟩ h2
  cases r

/-- Without `right` what shows is never reached. -/
theorem right_forced {E : Rule X} {δ} (h : Reads E δ) : uses .right E = true := by
  by_contra q; simp only [Bool.not_eq_true] at q
  obtain ⟨n, h1⟩ := (h .whole (mark .left) _).2 r_whole
  have h2 := (h .whole (mark .right) _).2 r_whole
  obtain ⟨w, hw, r⟩ := run_alikeL q n E _ (two (δ .whole) (mark .right)) _ q (.two (.rfl' _)) h1
  cases one_result ⟨n, hw⟩ h2
  cases r

/-! ## `again` -/
def depth : Built X → Nat | quale _ => 0 | two a b => max (depth a) (depth b) + 1
/-- How much deeper than its input a rule can go in one pass; bounds every kept thing. -/
def reach : Rule X → Nat
  | .whole => 0
  | .keep t => depth t
  | .unite a b => reach a + reach b + 1
  | .left a => reach a
  | .right a => reach a
  | .same a b c d => reach a + reach b + reach c + reach d
  | .again a => reach a

theorem depth_bound {p : Rule X} : ∀ n e x v, uses .again e = false →
    run p n e x = some v → depth v ≤ depth x + reach e := by
  intro n
  induction n with
  | zero => intro e x v _ h; simp [run] at h
  | succ n ih =>
    intro e x v he h
    cases e <;> simp [uses] at he
    · simp only [run, Option.some.injEq] at h; subst h; simp [reach]
    · simp only [run, Option.some.injEq] at h; subst h; simp [reach]
    · simp only [run, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, w, hw, rfl⟩ := h
      have := ih _ _ _ he.1 hu; have := ih _ _ _ he.2 hw
      simp only [depth, reach]; omega
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      have := ih _ _ _ he hu
      cases u with
      | quale => simp at e
      | two a b => simp only [Option.some.injEq] at e; subst e; simp only [depth, reach] at *; omega
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      have := ih _ _ _ he hu
      cases u with
      | quale => simp at e
      | two a b => simp only [Option.some.injEq] at e; subst e; simp only [depth, reach] at *; omega
    · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, e⟩ := h
      simp only [reach]
      split at e
      · have := ih _ _ _ h3 e; omega
      · have := ih _ _ _ h4 e; omega

/-- A row of `n` marks, and a system that answers it with something twice as deep. -/
def row : Nat → Built X
  | 0 => two (mark .whole) (mark .whole)
  | n+1 => two (row n) (mark .again)
def grown : Nat → Built X
  | 0 => mark .whole
  | n+1 => two (two (grown n) (mark .whole)) (mark .whole)
def grower : Rule X :=
  .same (.right .whole) (.keep (mark .again))
    (.unite (.unite (.again (.left .whole)) (.keep (mark .whole))) (.keep (mark .whole)))
    (.keep (mark .whole))
theorem grower_grows : ∀ n, System (grower : Rule X) (row n) (grown n)
  | 0 => r_same (r_right r_whole) r_keep (by simpa [sameQuale, mark] using r_keep)
  | n+1 => r_same (r_right r_whole) r_keep (by
      simpa [sameQuale, mark] using
        r_unite (r_unite (r_again (r_left r_whole) (grower_grows n)) r_keep) r_keep)
omit [DecidableEq X] in
theorem depth_row : ∀ n, depth (row n : Built X) = n + 1
  | 0 => rfl | n+1 => by simp [row, depth, depth_row n, mark]
omit [DecidableEq X] in
theorem depth_grown : ∀ n, depth (grown n : Built X) = 2 * n
  | 0 => rfl | n+1 => by simp [grown, depth, depth_grown n, mark]; omega

theorem again_forced {E : Rule X} {δ} (h : Reads E δ) : uses .again E = true := by
  by_contra q; simp only [Bool.not_eq_true] at q
  let N := depth (δ grower) + reach E + 3
  obtain ⟨n, hn⟩ := (h grower (row N) _).2 (grower_grows N)
  have := depth_bound n E _ _ q hn
  rw [depth_grown] at this; simp only [depth, depth_row] at this; omega

/-! ## `same` -/
/-- With no test, every part of a rule is carried out, so `again` always comes round. -/
theorem no_test_no_end {p : Rule X} : ∀ n e x v, uses .same e = false → uses .again e = true →
    run p n e x = some v → ∃ m < n, ∃ y w, run p m p y = some w := by
  intro n
  induction n with
  | zero => intro e x v _ _ h; simp [run] at h
  | succ n ih =>
    intro e x v he ha h
    have up : (∃ m < n, ∃ y w, run p m p y = some w) → ∃ m < n+1, ∃ y w, run p m p y = some w :=
      fun ⟨m, l, r⟩ => ⟨m, by omega, r⟩
    cases e <;> simp [uses] at he ha
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, -⟩ := h
      rcases ha with ha | ha
      · exact up (ih _ _ _ he.1 ha hu)
      · exact up (ih _ _ _ he.2 ha hw)
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, -⟩ := h; exact up (ih _ _ _ he ha hu)
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, -⟩ := h; exact up (ih _ _ _ he ha hu)
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, -, h⟩ := h; exact ⟨n, by omega, u, v, h⟩

theorem same_forced {E : Rule X} {δ} (h : Reads E δ) : uses .same E = true := by
  by_contra q; simp only [Bool.not_eq_true] at q
  have none : ∀ n x v, run E n E x ≠ some v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x v hr
      obtain ⟨m, l, y, w, r⟩ := no_test_no_end n E x v q (again_forced h) hr
      exact ih m l y w r
  obtain ⟨n, hn⟩ := (h .whole (mark .left) _).2 r_whole
  exact none _ _ _ hn

/-! ## `unite` -/
theorem no_unite {p : Rule X} (G : Built X → Prop) (hl : ∀ a b, G (two a b) → G a)
    (hr : ∀ a b, G (two a b) → G b) (hk : ∀ t, depth t ≤ reach p → G t)
    (hp : uses .unite p = false) : ∀ n e x v, uses .unite e = false → reach e ≤ reach p →
    G x → run p n e x = some v → G v := by
  intro n
  induction n with
  | zero => intro e x v _ _ _ h; simp [run] at h
  | succ n ih =>
    intro e x v he re gx h
    cases e <;> simp [uses] at he <;> simp only [reach] at re
    · simp only [run, Option.some.injEq] at h; subst h; exact gx
    · simp only [run, Option.some.injEq] at h; subst h; exact hk _ re
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      have g := ih _ _ _ he re gx hu
      cases u with
      | quale => simp at e
      | two a b => simp only [Option.some.injEq] at e; subst e; exact hl _ _ g
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      have g := ih _ _ _ he re gx hu
      cases u with
      | quale => simp at e
      | two a b => simp only [Option.some.injEq] at e; subst e; exact hr _ _ g
    · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, e⟩ := h
      split at e
      · exact ih _ _ _ h3 (by omega) gx e
      · exact ih _ _ _ h4 (by omega) gx e
    · simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      exact ih _ _ _ hp le_rfl (ih _ _ _ he re gx hu) e

theorem unite_forced {E : Rule X} {δ} (h : Reads E δ) : uses .unite E = true := by
  by_contra q; simp only [Bool.not_eq_true] at q
  let p : Rule X := .unite .whole .whole
  let x : Built X := row (depth (δ p) + reach E)
  have dx : depth x = depth (δ p) + reach E + 1 := depth_row _
  obtain ⟨n, hn⟩ := (h p x _).2 (r_unite r_whole r_whole)
  have := no_unite (p := E) (fun t => t = two (δ p) x ∨ depth t ≤ depth x)
    (by rintro a b (e | e)
        · cases e; right; omega
        · right; simp only [depth] at e; omega)
    (by rintro a b (e | e)
        · cases e; right; omega
        · right; simp only [depth] at e; omega)
    (fun t ht => .inr (by omega)) q n E _ _ q le_rfl (.inl rfl) hn
  rcases this with e | e
  · injection e with e; have := congrArg depth e; omega
  · simp only [depth] at e; omega

/-- Six abilities every reader has, whatever way descriptions are written. -/
theorem six_forced {E : Rule X} {δ} (h : Reads E δ) :
    ∀ m : Mark, m ≠ .keep → uses m E = true := by
  intro m hm
  cases m
  · exact whole_forced h
  · exact absurd rfl hm
  · exact unite_forced h
  · exact left_forced h
  · exact right_forced h
  · exact same_forced h
  · exact again_forced h

/-! ## `keep` is not forced: the marks can come with the description -/
namespace NoKeep
/-- The marks to test against, carried inside the description. -/
def key : Built X := two (mark .whole) (two (mark .keep) (two (mark .unite)
  (two (mark .left) (two (mark .right) (mark .same)))))
def write (p : Rule X) : Built X := two (two key (describe p)) (describe p)
def at' (d g x : Built X) : Built X := two (two (two key d) g) x

def C : Rule X := .left (.left .whole)
def K : Rule X := .left C
def P : Rule X := .right C
def G : Rule X := .right (.left .whole)
def A : Rule X := .right G
def Sh : Rule X := .right .whole
def rd (a : Rule X) : Rule X := .again (.unite (.unite C a) Sh)
def pick (k c d : Rule X) : Rule X := .same (.left G) k c d
def k0 : Rule X := .left K
def k1 : Rule X := .left (.right K)
def k2 : Rule X := .left (.right (.right K))
def k3 : Rule X := .left (.right (.right (.right K)))
def k4 : Rule X := .left (.right (.right (.right (.right K))))
def k5 : Rule X := .right (.right (.right (.right (.right K))))

def reader : Rule X :=
  pick k0 Sh <|
  pick k1 A <|
  pick k2 (.unite (rd (.left A)) (rd (.right A))) <|
  pick k3 (.left (rd A)) <|
  pick k4 (.right (rd A)) <|
  pick k5 (.same (rd (.left (.left A))) (rd (.right (.left A)))
                 (rd (.left (.right A))) (rd (.right (.right A)))) <|
  .again (.unite (.unite C P) (rd A))

omit [DecidableEq X] in
theorem no_keep : uses .keep (reader : Rule X) = false := rfl

section
variable {p a c e k : Rule X} {d x g u v : Built X} {s m : Mark} {n : Nat}
theorem r_Sh : Runs p Sh (at' d g x) x := r_right r_whole
theorem r_C : Runs p C (at' d g x) (two key d) := r_left (r_left r_whole)
theorem r_K : Runs p K (at' d g x) key := r_left r_C
theorem r_P : Runs p P (at' d g x) d := r_right r_C
theorem r_A : Runs p A (at' d (two u v) x) v := r_right (r_right (r_left r_whole))
theorem r_M : Runs p (.left G) (at' d (two u v) x) u := r_left (r_right (r_left r_whole))
theorem r0 : Runs p k0 (at' d g x) (mark .whole) := r_left r_K
theorem r1 : Runs p k1 (at' d g x) (mark .keep) := r_left (r_right r_K)
theorem r2 : Runs p k2 (at' d g x) (mark .unite) := r_left (r_right (r_right r_K))
theorem r3 : Runs p k3 (at' d g x) (mark .left) := r_left (r_right (r_right (r_right r_K)))
theorem r4 : Runs p k4 (at' d g x) (mark .right) :=
  r_left (r_right (r_right (r_right (r_right r_K))))
theorem r5 : Runs p k5 (at' d g x) (mark .same) :=
  r_right (r_right (r_right (r_right (r_right r_K))))

theorem r_pick (hk : Runs p k (at' d (two (mark s) g) x) (mark m))
    (h : Runs p (if s = m then c else e) (at' d (two (mark s) g) x) v) :
    Runs p (pick k c e) (at' d (two (mark s) g) x) v := by
  refine r_same r_M hk ?_
  by_cases q : s = m <;> simpa [sameQuale, mark, q] using h
theorem r_rd (h : Runs p a (at' d g x) u) (h' : Runs p p (at' d u x) v) :
    Runs p (rd a) (at' d g x) v := r_again (r_unite (r_unite r_C h) r_Sh) h'
theorem i_pick (hk : Runs p k (at' d (two (mark s) g) x) (mark m))
    (h : run p n (pick k c e) (at' d (two (mark s) g) x) = some v) :
    ∃ j < n, run p j (if s = m then c else e) (at' d (two (mark s) g) x) = some v := by
  cases n with
  | zero => simp [run] at h
  | succ n =>
    simp only [pick, run, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, w, hw, e⟩ := h
    have hu := one_result ⟨n, hu⟩ r_M
    have hw := one_result ⟨n, hw⟩ hk
    subst hu hw
    refine ⟨n, by omega, ?_⟩
    by_cases q : s = m <;> simpa [sameQuale, mark, q] using e
theorem i_rd (ha : Runs p a (at' d g x) u) (h : run p n (rd a) (at' d g x) = some v) :
    ∃ j < n, run p j p (at' d u x) = some v := by
  cases n with
  | zero => simp [run] at h
  | succ n =>
    simp only [rd, run, Option.bind_eq_some_iff] at h
    obtain ⟨w, hw, e⟩ := h
    have := one_result ⟨n, hw⟩ (r_unite (r_unite r_C ha) r_Sh)
    subst this; exact ⟨n, by omega, e⟩
end

theorem complete (p : Rule X) (n : Nat) : ∀ e x v, run p n e x = some v →
    Runs reader reader (at' (describe p) (describe e) x) v := by
  induction n with
  | zero => intro e x v h; simp [run] at h
  | succ n ih =>
    intro e x v h
    cases e with
    | whole =>
      simp only [run, Option.some.injEq] at h; subst h
      exact r_pick r0 (by simpa using r_Sh)
    | keep t =>
      simp only [run, Option.some.injEq] at h; subst h
      exact r_pick r0 (by simpa using r_pick r1 (by simpa using r_A))
    | unite a b =>
      simp only [run, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, w, hw, rfl⟩ := h
      refine r_pick r0 ?_; simp only [reduceCtorEq, if_false]
      refine r_pick r1 ?_; simp only [reduceCtorEq, if_false]
      refine r_pick r2 ?_; simp only [if_true]
      exact r_unite (r_rd (r_left r_A) (ih _ _ _ hu)) (r_rd (r_right r_A) (ih _ _ _ hw))
    | left a =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      cases u with
      | quale _ => simp at e
      | two u w =>
        simp only [Option.some.injEq] at e; subst e
        refine r_pick r0 ?_; simp only [reduceCtorEq, if_false]
        refine r_pick r1 ?_; simp only [reduceCtorEq, if_false]
        refine r_pick r2 ?_; simp only [reduceCtorEq, if_false]
        refine r_pick r3 ?_; simp only [if_true]
        exact r_left (r_rd r_A (ih _ _ _ hu))
    | right a =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      cases u with
      | quale _ => simp at e
      | two u w =>
        simp only [Option.some.injEq] at e; subst e
        refine r_pick r0 ?_; simp only [reduceCtorEq, if_false]
        refine r_pick r1 ?_; simp only [reduceCtorEq, if_false]
        refine r_pick r2 ?_; simp only [reduceCtorEq, if_false]
        refine r_pick r3 ?_; simp only [reduceCtorEq, if_false]
        refine r_pick r4 ?_; simp only [if_true]
        exact r_right (r_rd r_A (ih _ _ _ hu))
    | same a b c d =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, e⟩ := h
      refine r_pick r0 ?_; simp only [reduceCtorEq, if_false]
      refine r_pick r1 ?_; simp only [reduceCtorEq, if_false]
      refine r_pick r2 ?_; simp only [reduceCtorEq, if_false]
      refine r_pick r3 ?_; simp only [reduceCtorEq, if_false]
      refine r_pick r4 ?_; simp only [reduceCtorEq, if_false]
      refine r_pick r5 ?_; simp only [if_true]
      refine r_same (r_rd (r_left (r_left r_A)) (ih _ _ _ hu))
        (r_rd (r_right (r_left r_A)) (ih _ _ _ hw)) ?_
      split at e <;> rename_i q <;> simp only [q, if_true, if_false, Bool.false_eq_true]
      · exact r_rd (r_left (r_right r_A)) (ih _ _ _ e)
      · exact r_rd (r_right (r_right r_A)) (ih _ _ _ e)
    | again a =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      refine r_pick r0 ?_; simp only [reduceCtorEq, if_false]
      refine r_pick r1 ?_; simp only [reduceCtorEq, if_false]
      refine r_pick r2 ?_; simp only [reduceCtorEq, if_false]
      refine r_pick r3 ?_; simp only [reduceCtorEq, if_false]
      refine r_pick r4 ?_; simp only [reduceCtorEq, if_false]
      refine r_pick r5 ?_; simp only [reduceCtorEq, if_false]
      exact r_again (r_unite (r_unite r_C r_P) (r_rd r_A (ih _ _ _ hu))) (ih _ _ _ e)

theorem sound (p : Rule X) (n : Nat) : ∀ e x v,
    run reader n reader (at' (describe p) (describe e) x) = some v → Runs p e x v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro e x v h
    obtain ⟨n1, l1, h⟩ := i_pick (s := match e with
      | .whole => .whole | .keep _ => .keep | .unite .. => .unite | .left _ => .left
      | .right _ => .right | .same .. => .same | .again _ => .again)
      (g := match e with
      | .whole => mark .whole | .keep t => t | .unite a b => two (describe a) (describe b)
      | .left a => describe a | .right a => describe a
      | .same a b c d => two (two (describe a) (describe b)) (two (describe c) (describe d))
      | .again a => describe a) r0 (by cases e <;> exact h)
    cases e with
    | whole => exact one_result ⟨n1, by simpa using h⟩ r_Sh ▸ r_whole
    | keep t =>
      simp only [reduceCtorEq, if_false] at h
      obtain ⟨n2, l2, h⟩ := i_pick r1 h
      exact one_result ⟨n2, by simpa using h⟩ r_A ▸ r_keep
    | unite a b =>
      simp only [reduceCtorEq, if_false] at h
      obtain ⟨n2, l2, h⟩ := i_pick r1 h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨n3, l3, h⟩ := i_pick r2 h; simp only [if_true] at h
      cases n3 with
      | zero => simp [run] at h
      | succ j =>
        simp only [run, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨u, hu, w, hw, rfl⟩ := h
        obtain ⟨i, li, hu⟩ := i_rd (r_left r_A) hu
        obtain ⟨i', li', hw⟩ := i_rd (r_right r_A) hw
        exact r_unite (ih i (by omega) _ _ _ hu) (ih i' (by omega) _ _ _ hw)
    | left a =>
      simp only [reduceCtorEq, if_false] at h
      obtain ⟨n2, l2, h⟩ := i_pick r1 h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨n3, l3, h⟩ := i_pick r2 h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨n4, l4, h⟩ := i_pick r3 h; simp only [if_true] at h
      cases n4 with
      | zero => simp [run] at h
      | succ j =>
        simp only [run, Option.bind_eq_some_iff] at h
        obtain ⟨u, hu, e⟩ := h
        obtain ⟨i, li, hu⟩ := i_rd r_A hu
        cases u with
        | quale _ => simp at e
        | two u w =>
          simp only [Option.some.injEq] at e; subst e; exact r_left (ih i (by omega) _ _ _ hu)
    | right a =>
      simp only [reduceCtorEq, if_false] at h
      obtain ⟨n2, l2, h⟩ := i_pick r1 h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨n3, l3, h⟩ := i_pick r2 h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨n4, l4, h⟩ := i_pick r3 h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨n5, l5, h⟩ := i_pick r4 h; simp only [if_true] at h
      cases n5 with
      | zero => simp [run] at h
      | succ j =>
        simp only [run, Option.bind_eq_some_iff] at h
        obtain ⟨u, hu, e⟩ := h
        obtain ⟨i, li, hu⟩ := i_rd r_A hu
        cases u with
        | quale _ => simp at e
        | two u w =>
          simp only [Option.some.injEq] at e; subst e; exact r_right (ih i (by omega) _ _ _ hu)
    | same a b c d =>
      simp only [reduceCtorEq, if_false] at h
      obtain ⟨n2, l2, h⟩ := i_pick r1 h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨n3, l3, h⟩ := i_pick r2 h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨n4, l4, h⟩ := i_pick r3 h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨n5, l5, h⟩ := i_pick r4 h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨n6, l6, h⟩ := i_pick r5 h; simp only [if_true] at h
      cases n6 with
      | zero => simp [run] at h
      | succ j =>
        simp only [run, Option.bind_eq_some_iff] at h
        obtain ⟨u, hu, w, hw, e⟩ := h
        obtain ⟨i, li, hu⟩ := i_rd (r_left (r_left r_A)) hu
        obtain ⟨i', li', hw⟩ := i_rd (r_right (r_left r_A)) hw
        refine r_same (ih i (by omega) _ _ _ hu) (ih i' (by omega) _ _ _ hw) ?_
        split at e <;> rename_i q <;> simp only [q, if_true, if_false, Bool.false_eq_true]
        · obtain ⟨l, ll, e⟩ := i_rd (r_left (r_right r_A)) e
          exact ih l (by omega) _ _ _ e
        · obtain ⟨l, ll, e⟩ := i_rd (r_right (r_right r_A)) e
          exact ih l (by omega) _ _ _ e
    | again a =>
      simp only [reduceCtorEq, if_false] at h
      obtain ⟨n2, l2, h⟩ := i_pick r1 h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨n3, l3, h⟩ := i_pick r2 h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨n4, l4, h⟩ := i_pick r3 h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨n5, l5, h⟩ := i_pick r4 h; simp only [reduceCtorEq, if_false] at h
      obtain ⟨n6, l6, h⟩ := i_pick r5 h; simp only [reduceCtorEq, if_false] at h
      cases n6 with
      | zero => simp [run] at h
      | succ j =>
        simp only [run, Option.bind_eq_some_iff] at h
        obtain ⟨w, hw, e⟩ := h
        cases j with
        | zero => simp [run] at hw
        | succ j =>
          rw [run] at hw
          simp only [Option.bind_eq_some_iff, Option.some.injEq] at hw
          obtain ⟨w1, h1, w2, h2, rfl⟩ := hw
          cases one_result ⟨j, h1⟩ (r_unite r_C r_P)
          obtain ⟨i, li, h2⟩ := i_rd r_A h2
          exact r_again (ih i (by omega) _ _ _ h2) (ih _ (by omega) _ _ _ e)

/-- A reader that never uses `keep`. -/
theorem reads : Reads (reader : Rule X) write := fun p x v =>
  ⟨fun ⟨n, h⟩ => sound p n p x v h, fun ⟨n, h⟩ => complete p n p x v h⟩

end NoKeep

/-- So, for a reader, an ability is forced exactly when it is not `keep`. -/
theorem forced_iff (m : Mark) :
    (∀ (E : Rule X) (δ : Rule X → Built X), Reads E δ → uses m E = true) ↔ m ≠ .keep :=
  ⟨fun h e => by subst e; simpa [NoKeep.no_keep] using h _ _ NoKeep.reads,
   fun hm _ _ h => six_forced h m hm⟩

#print axioms six_forced
#print axioms NoKeep.reads
#print axioms forced_iff
end Kamea.SelfDescription
