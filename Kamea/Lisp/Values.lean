import Kamea.Closed

/-! # Text and values, in the ten-form Lisp
What `Kamea/Small/Values.lean` shows for the six forms, for a larger language: it has many atoms,
errors, and a form for quotation. So the pairing of text and values is not peculiar to one. -/
set_option linter.unusedSectionVars false
namespace Kamea.Lisp.Values
open Kamea.Lisp Names
variable {A : Type} [DecidableEq A] [Truth A] [Names A]

mutual
/-- The second may stand where the first does: the same, or made of what stands for its parts, or
what the interpreter gives for it. Only the variables a function can name matter. -/
inductive S : Val A → Val A → Prop
  | atom {a} : S (.atom a) (.atom a)
  | pair {x y x' y'} : S x x' → S y y' → S (.pair x y) (.pair x' y')
  | same {k b ρ ρ'} : SE k ρ ρ' → closedAt (k+1) b → S (.fn b ρ) (.fn b ρ')
  | read {k b ρ u} : SL k ρ u → closedAt (k+1) b → S (.fn b ρ) (lamV (rep b) u)
inductive SE : Nat → Env A → Env A → Prop
  | zero {ρ ρ'} : SE 0 ρ ρ'
  | cons {k v w ρ ρ'} : S v w → SE k ρ ρ' → SE (k+1) (.cons v ρ) (.cons w ρ')
inductive SL : Nat → Env A → Val A → Prop
  | zero {ρ u} : SL 0 ρ u
  | cons {k v w ρ u} : S v w → SL k ρ u → SL (k+1) (.cons v ρ) (.pair w u)
end
/-- So for results: an error is the same error, with something like at fault. -/
inductive RS (T : Val A → Val A → Prop) : Res A → Res A → Prop
  | val {v w} : T v w → RS T (.val v) (.val w)
  | unbound : RS T (.err .unbound) (.err .unbound)
  | notFn {v w} : T v w → RS T (.err (.notFn v)) (.err (.notFn w))
  | notPair {v w} : T v w → RS T (.err (.notPair v)) (.err (.notPair w))
  | notAtom {v w} : T v w → RS T (.err (.notAtom v)) (.err (.notAtom w))
  | notTruth {v w} : T v w → RS T (.err (.notTruth v)) (.err (.notTruth w))
omit [DecidableEq A] [Truth A] [Names A] in
theorem RS.map {T T' : Val A → Val A → Prop} (f : ∀ v w, T v w → T' v w) {r r'} (h : RS T r r') : RS T' r r' := by
  cases h <;> constructor <;> exact f _ _ (by assumption)
omit [DecidableEq A] [Truth A] [Names A] in
theorem RS.isErr {T : Val A → Val A → Prop} {e : Err A} {r} (h : RS T (.err e) r) : ∃ e', r = .err e' := by
  cases h <;> exact ⟨_, rfl⟩

theorem SE.get : ∀ {k} {ρ ρ' : Env A} (i : Nat), SE k ρ ρ' → i < k → ∃ v w, ρ.get i = .val v ∧ ρ'.get i = .val w ∧ S v w
  | _, _, _, 0, .cons a _, _ => ⟨_, _, rfl, rfl, a⟩
  | _, _, _, i+1, .cons _ b, h => SE.get i b (Nat.lt_of_succ_lt_succ h)
theorem SL.get : ∀ {k} {ρ : Env A} {u} (i n : Nat), SL k ρ u → i < k → i < n →
    ∃ v w, ρ.get i = .val v ∧ M n (repVar i) u = some (.val w) ∧ S v w
  | _, _, _, _, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _, _, _, 0, _+1, .cons a _, _, _ => ⟨_, _, rfl, m_here, a⟩
  | _, _, _, i+1, n+1, .cons _ b, h, h' => by
    obtain ⟨v, w, e, r, q⟩ := SL.get i n b (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
    exact ⟨v, w, e, m_out.trans r, q⟩
theorem S.un {v w : Val A} (h : S v w) (o : Un) : RS S (o.on v) (o.on w) := by
  cases h with
  | atom => cases o <;> first | exact .notPair .atom | exact .val .atom
  | pair a b => cases o <;> first | exact .val a | exact .val b | exact .val .atom
  | same a b => cases o <;> first | exact .notPair (.same a b) | exact .val .atom
  | read a b => cases o <;> first | exact .notPair (.read a b) | exact .val .atom
theorem S.bin {v w v' w' : Val A} (h : S v w) (h' : S v' w') (o : Bin) : RS S (o.on v v') (o.on w w') := by
  cases o with
  | cons => exact .val (.pair h h')
  | eq =>
    cases h with
    | atom => cases h' with
      | atom => exact .val .atom
      | pair a b => exact .notAtom (.pair a b)
      | same a b => exact .notAtom (.same a b)
      | read a b => exact .notAtom (.read a b)
    | pair a b => cases h' <;> exact .notAtom (.pair a b)
    | same a b => cases h' <;> exact .notAtom (.same a b)
    | read a b => cases h' <;> exact .notAtom (.read a b)
theorem S.atom_iff {v w : Val A} (h : S v w) (a : A) : v = .atom a ↔ w = .atom a := by
  cases h <;> simp [lamV]
theorem S.data_iff {v w : Val A} (s : S v w) : ∀ d : Data A, v = d.toVal ↔ w = d.toVal := by
  intro d
  induction d generalizing v w with
  | atom a => exact s.atom_iff a
  | pair x y i j =>
    cases s with
    | pair a b => simp [Data.toVal, i a, j b]
    | _ => simp [Data.toVal, lamV]

/-! ## Run and read, side by side -/
/-- A program run with variables, or read by the interpreter with a list of them. -/
def D (n : Nat) (m : Env A ⊕ Val A) (p : Prog A) : Option (Res A) :=
  match m with | .inl ρ => calc' n ρ p | .inr u => M n (rep p) u
def SM (k : Nat) (ρ : Env A) : Env A ⊕ Val A → Prop | .inl ρ' => SE k ρ ρ' | .inr u => SL k ρ u
theorem more {n n' : Nat} {m} {p : Prog A} {r} (k : D n m p = some r) (h : n ≤ n') : D n' m p = some r := by
  cases m <;> exact calc_mono h k
theorem same_run {n n' : Nat} {m} {p : Prog A} {r r'} (h : D n m p = some r) (k : D n' m p = some r') : r = r' :=
  Option.some.inj ((more h (Nat.le_max_left n n')).symm.trans (more k (Nat.le_max_right n n')))
omit [DecidableEq A] [Truth A] [Names A] in
theorem st {o o' : Option (Res A)} {k k' : Val A → Option (Res A)} {r}
    (h1 : ∀ r, o = some r → o' = some r) (h2 : ∀ v r, k v = some r → k' v = some r)
    (h : andThen o k = some r) : andThen o' k' = some r := by
  rcases andThen_some.1 h with ⟨e, q, rfl⟩ | ⟨v, q, q'⟩
  · rw [h1 _ q]; rfl
  · rw [h1 _ q]; exact h2 _ _ q'
theorem ch {v : Val A} {t e t' e' : Option (Res A)} {r} (h1 : ∀ r, t = some r → t' = some r) (h2 : ∀ r, e = some r → e' = some r)
    (h : choose v t e = some r) : choose v t' e' = some r := by
  rcases choose_some h with ⟨rfl, q⟩ | ⟨rfl, q⟩ | ⟨a, b, rfl⟩
  · rw [choose_tt]; exact h1 _ q
  · rw [choose_ff]; exact h2 _ q
  · exact choose_bad a b
section
variable {n : Nat} {m : Env A ⊕ Val A} {f x c t e a b : Prog A} {r : Res A}
theorem up (p : Prog A) : ∀ r, D n m p = some r → D (n+1) m p = some r := fun _ h => more h (Nat.le_succ n)
/-- Each form, from its parts and back. Entering a function is what costs. -/
theorem app_up (h : (andThen (D n m f) fun v => andThen (D n m x) fun w => enter (calc' n) v w) = some r) :
    D (n+1) m (.app f x) = some r := by
  cases m with
  | inl ρ => exact st (o := D n (.inl ρ) f) (up f) (fun v _ => st (o := D n (.inl ρ) x) (up x) fun _ _ k => k) h
  | inr u => exact m_app.trans h
theorem app_down (h : D (n+1) m (.app f x) = some r) :
    (andThen (D (n+1) m f) fun v => andThen (D (n+1) m x) fun w => enter (calc' n) v w) = some r := by
  cases m with
  | inl ρ => exact h
  | inr u => exact st (o := D n (.inr u) f) (up f) (fun v _ => st (o := D n (.inr u) x) (up x) fun _ _ k => k) (m_app.symm.trans h)
theorem ite_up (h : (andThen (D n m c) fun v => choose v (D n m t) (D n m e)) = some r) : D (n+1) m (.ite c t e) = some r := by
  cases m with
  | inl ρ => exact st (o := D n (.inl ρ) c) (up c) (fun v _ => ch (t := D n (.inl ρ) t) (e := D n (.inl ρ) e) (up t) (up e)) h
  | inr u => exact m_ite.trans h
theorem ite_down (h : D (n+1) m (.ite c t e) = some r) :
    (andThen (D (n+1) m c) fun v => choose v (D (n+1) m t) (D (n+1) m e)) = some r := by
  cases m with
  | inl ρ => exact h
  | inr u => exact st (o := D n (.inr u) c) (up c) (fun v _ => ch (t := D n (.inr u) t) (e := D n (.inr u) e) (up t) (up e)) (m_ite.symm.trans h)
theorem un_up {o : Un} (h : (andThen (D n m a) fun v => some (o.on v)) = some r) : D (n+1) m (.un o a) = some r := by
  cases m with
  | inl ρ => exact st (o := D n (.inl ρ) a) (up a) (fun _ _ k => k) h
  | inr u => exact m_un.trans h
theorem un_down {o : Un} (h : D (n+1) m (.un o a) = some r) : (andThen (D (n+1) m a) fun v => some (o.on v)) = some r := by
  cases m with
  | inl ρ => exact h
  | inr u => exact st (o := D n (.inr u) a) (up a) (fun _ _ k => k) (m_un.symm.trans h)
theorem bin_up {o : Bin} (h : (andThen (D n m a) fun v => andThen (D n m b) fun w => some (o.on v w)) = some r) :
    D (n+1) m (.bin o a b) = some r := by
  cases m with
  | inl ρ => exact st (o := D n (.inl ρ) a) (up a) (fun v _ => st (o := D n (.inl ρ) b) (up b) fun _ _ k => k) h
  | inr u => exact m_bin.trans h
theorem bin_down {o : Bin} (h : D (n+1) m (.bin o a b) = some r) :
    (andThen (D (n+1) m a) fun v => andThen (D (n+1) m b) fun w => some (o.on v w)) = some r := by
  cases m with
  | inl ρ => exact h
  | inr u => exact st (o := D n (.inr u) a) (up a) (fun v _ => st (o := D n (.inr u) b) (up b) fun _ _ k => k) (m_bin.symm.trans h)
end

/-- What a program comes to, it comes to with the others in place, run or read. -/
theorem S.go : ∀ (n : Nat) (p : Prog A) {k ρ m r}, closedAt k p → SM k ρ m → D n (.inl ρ) p = some r →
    ∃ n' r', D n' m p = some r' ∧ RS S r r' := by
  intro n
  induction n with
  | zero => intro p k ρ m r _ _ h; cases h
  | succ n ih =>
  intro p
  induction p with
  | quote d =>
    intro k ρ m r c q h; cases h
    have s : S d.toVal d.toVal := by
      clear q c; induction d with | atom => exact .atom | pair _ _ i j => exact .pair i j
    cases m with
    | inl => exact ⟨1, _, rfl, .val s⟩
    | inr => exact ⟨1, _, m_quote, .val s⟩
  | var i =>
    intro k ρ m r c q h; cases h
    cases m with
    | inl => obtain ⟨v, w, a, b, s⟩ := SE.get i q c; rw [a]; exact ⟨1, _, congrArg some b, .val s⟩
    | inr => obtain ⟨v, w, a, b, s⟩ := SL.get i (i+1) q c (Nat.lt_succ_self i); rw [a]; exact ⟨i+1, _, b, .val s⟩
  | lam b =>
    intro k ρ m r c q h; cases h
    cases m with
    | inl => exact ⟨1, _, rfl, .val (.same q c)⟩
    | inr => exact ⟨1, _, m_lam, .val (.read q c)⟩
  | app f x i1 i2 =>
    intro k ρ m r c q h
    rcases andThen_some.1 (app_down h) with ⟨e, h1, rfl⟩ | ⟨v, h1, h⟩ <;> obtain ⟨n1, r1, g1, s1⟩ := i1 c.1 q h1
    · obtain ⟨e', rfl⟩ := s1.isErr; exact ⟨n1+1, _, app_up (aerr g1), s1⟩
    cases s1 with | @val _ v' s1 =>
    rcases andThen_some.1 h with ⟨e, h2, rfl⟩ | ⟨w, h2, h⟩ <;> obtain ⟨n2, r2, g2, s2⟩ := i2 c.2 q h2
    · obtain ⟨e', rfl⟩ := s2.isErr
      exact ⟨n1+n2+1, _, app_up (aeq (more g1 (by omega)) (aerr (more g2 (by omega)))), s2⟩
    cases s2 with | @val _ w' s2 =>
    obtain ⟨n3, r', g3, s3⟩ : ∃ n' r', enter (calc' n') v' w' = some r' ∧ RS S r r' := by
      cases s1 with
      | atom => cases h; exact ⟨0, _, rfl, .notFn .atom⟩
      | pair a b => cases h; exact ⟨0, _, rfl, .notFn (.pair a b)⟩
      | same a d => exact ih _ (m := .inl _) d (SE.cons s2 a) h
      | read a d => obtain ⟨n', r', g, s⟩ := ih _ (m := .inr _) d (SL.cons s2 a) h; exact ⟨n'+1, r', enter_lam.trans g, s⟩
    refine ⟨n1+n2+n3+1, r', app_up (aeq (more g1 (by omega)) (aeq (more g2 (by omega)) ?_)), s3⟩
    cases v' with
    | fn b σ => exact calc_mono (n := n3) (by omega) g3
    | _ => exact g3
  | ite d t e i1 i2 i3 =>
    intro k ρ m r c q h
    rcases andThen_some.1 (ite_down h) with ⟨e, h1, rfl⟩ | ⟨v, h1, h⟩ <;> obtain ⟨n1, r1, g1, s1⟩ := i1 c.1 q h1
    · obtain ⟨e', rfl⟩ := s1.isErr; exact ⟨n1+1, _, ite_up (aerr g1), s1⟩
    cases s1 with | val s1 =>
    rcases choose_some h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨a, b, rfl⟩
    · cases (s1.atom_iff _).1 rfl; obtain ⟨n2, r2, g2, s2⟩ := i2 c.2.1 q h'
      exact ⟨n1+n2+1, _, ite_up (aeq (more g1 (by omega)) (choose_tt.trans (more g2 (by omega)))), s2⟩
    · cases (s1.atom_iff _).1 rfl; obtain ⟨n2, r2, g2, s2⟩ := i3 c.2.2 q h'
      exact ⟨n1+n2+1, _, ite_up (aeq (more g1 (by omega)) (choose_ff.trans (more g2 (by omega)))), s2⟩
    · exact ⟨n1+1, _, ite_up (aeq g1 (choose_bad (fun k => a ((s1.atom_iff _).2 k)) (fun k => b ((s1.atom_iff _).2 k)))), .notTruth s1⟩
  | un o a i1 =>
    intro k ρ m r c q h
    rcases andThen_some.1 (un_down h) with ⟨e, h1, rfl⟩ | ⟨v, h1, h⟩ <;> obtain ⟨n1, r1, g1, s1⟩ := i1 c q h1
    · obtain ⟨e', rfl⟩ := s1.isErr; exact ⟨n1+1, _, un_up (aerr g1), s1⟩
    cases s1 with | val s1 => cases h; exact ⟨n1+1, _, un_up (aeq g1 rfl), s1.un o⟩
  | bin o a b i1 i2 =>
    intro k ρ m r c q h
    rcases andThen_some.1 (bin_down h) with ⟨e, h1, rfl⟩ | ⟨v, h1, h⟩ <;> obtain ⟨n1, r1, g1, s1⟩ := i1 c.1 q h1
    · obtain ⟨e', rfl⟩ := s1.isErr; exact ⟨n1+1, _, bin_up (aerr g1), s1⟩
    cases s1 with | val s1 =>
    rcases andThen_some.1 h with ⟨e, h2, rfl⟩ | ⟨w, h2, h⟩ <;> obtain ⟨n2, r2, g2, s2⟩ := i2 c.2 q h2
    · obtain ⟨e', rfl⟩ := s2.isErr
      exact ⟨n1+n2+1, _, bin_up (aeq (more g1 (by omega)) (aerr (more g2 (by omega)))), s2⟩
    cases s2 with | val s2 =>
    cases h; exact ⟨n1+n2+1, _, bin_up (aeq (more g1 (by omega)) (aeq (more g2 (by omega)) rfl)), s1.bin s2 o⟩

/-- And back: with the others in place it comes to nothing else. -/
theorem S.back : ∀ (n : Nat) (p : Prog A) {k ρ m r'}, closedAt k p → SM k ρ m → D n m p = some r' →
    ∃ n' r, D n' (.inl ρ) p = some r ∧ RS S r r' := by
  -- it is enough that the first comes to something
  suffices H : ∀ (n : Nat) (p : Prog A) {k ρ z r'}, closedAt k p → SM k ρ z → D n z p = some r' →
      ∃ n' r, D n' (.inl ρ) p = some r by
    intro n p k ρ m r' c q h
    obtain ⟨n', r, g⟩ := H n p c q h
    obtain ⟨n2, r2, g2, s⟩ := S.go n' p c q g
    cases same_run g2 h; exact ⟨n', r, g, s⟩
  intro n
  induction n using Nat.strongRecOn with | _ n ih =>
  cases n with
  | zero => intro p k ρ m r' _ _ h; cases m <;> cases h
  | succ n =>
  intro p
  have part : ∀ {p : Prog A} {k ρ m r'}, (D (n+1) m p = some r' → ∃ n' r, D n' (.inl ρ) p = some r) → closedAt k p → SM k ρ m →
      D (n+1) m p = some r' → ∃ n' r, D n' (.inl ρ) p = some r ∧ RS S r r' := by
    intro p k ρ m r' i c q h
    obtain ⟨n', r, g⟩ := i h
    obtain ⟨n2, r2, g2, s⟩ := S.go n' p c q g
    cases same_run g2 h; exact ⟨n', r, g, s⟩
  induction p with
  | quote d => exact fun _ _ _ => ⟨1, _, rfl⟩
  | var i => exact fun _ _ _ => ⟨1, _, rfl⟩
  | lam b => exact fun _ _ _ => ⟨1, _, rfl⟩
  | app f x i1 i2 =>
    intro k ρ m r' c q h
    rcases andThen_some.1 (app_down h) with ⟨e, h1, rfl⟩ | ⟨v, h1, h⟩ <;> obtain ⟨n1, r1, g1, s1⟩ := part (i1 c.1 q) c.1 q h1
    · cases r1 with | val => cases s1 | err => exact ⟨n1+1, _, app_up (aerr g1)⟩
    cases s1 with | @val v0 _ s1 =>
    rcases andThen_some.1 h with ⟨e, h2, rfl⟩ | ⟨w, h2, h⟩ <;> obtain ⟨n2, r2, g2, s2⟩ := part (i2 c.2 q) c.2 q h2
    · cases r2 with
      | val => cases s2
      | err => exact ⟨n1+n2+1, _, app_up (aeq (more g1 (by omega)) (aerr (more g2 (by omega))))⟩
    cases s2 with | @val w0 _ s2 =>
    obtain ⟨n3, r, g3⟩ : ∃ n' r, enter (calc' n') v0 w0 = some r := by
      cases s1 with
      | atom => exact ⟨0, _, rfl⟩
      | pair a b => exact ⟨0, _, rfl⟩
      | same a d => exact ih n (Nat.lt_succ_self n) _ (z := .inl _) d (SE.cons s2 a) h
      | read a d =>
        cases n with
        | zero => cases h
        | succ n => exact ih n (by omega) _ (z := .inr _) d (SL.cons s2 a) (enter_lam.symm.trans h)
    refine ⟨n1+n2+n3+1, r, app_up (aeq (more g1 (by omega)) (aeq (more g2 (by omega)) ?_))⟩
    cases v0 with
    | fn b σ => exact calc_mono (n := n3) (by omega) g3
    | _ => exact g3
  | ite d t e i1 i2 i3 =>
    intro k ρ m r' c q h
    rcases andThen_some.1 (ite_down h) with ⟨e, h1, rfl⟩ | ⟨v, h1, h⟩ <;> obtain ⟨n1, r1, g1, s1⟩ := part (i1 c.1 q) c.1 q h1
    · cases r1 with | val => cases s1 | err => exact ⟨n1+1, _, ite_up (aerr g1)⟩
    cases s1 with | val s1 =>
    rcases choose_some h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨a, b, rfl⟩
    · cases (s1.atom_iff _).2 rfl; obtain ⟨n2, r2, g2⟩ := i2 c.2.1 q h'
      exact ⟨n1+n2+1, _, ite_up (aeq (more g1 (by omega)) (choose_tt.trans (more g2 (by omega))))⟩
    · cases (s1.atom_iff _).2 rfl; obtain ⟨n2, r2, g2⟩ := i3 c.2.2 q h'
      exact ⟨n1+n2+1, _, ite_up (aeq (more g1 (by omega)) (choose_ff.trans (more g2 (by omega))))⟩
    · exact ⟨n1+1, _, ite_up (aeq g1 (choose_bad (fun k => a ((s1.atom_iff _).1 k)) (fun k => b ((s1.atom_iff _).1 k))))⟩
  | un o a i1 =>
    intro k ρ m r' c q h
    rcases andThen_some.1 (un_down h) with ⟨e, h1, rfl⟩ | ⟨v, h1, h⟩ <;> obtain ⟨n1, r1, g1, s1⟩ := part (i1 c q) c q h1
    · cases r1 with | val => cases s1 | err => exact ⟨n1+1, _, un_up (aerr g1)⟩
    cases s1 with | val s1 => exact ⟨n1+1, _, un_up (aeq g1 rfl)⟩
  | bin o a b i1 i2 =>
    intro k ρ m r' c q h
    rcases andThen_some.1 (bin_down h) with ⟨e, h1, rfl⟩ | ⟨v, h1, h⟩ <;> obtain ⟨n1, r1, g1, s1⟩ := part (i1 c.1 q) c.1 q h1
    · cases r1 with | val => cases s1 | err => exact ⟨n1+1, _, bin_up (aerr g1)⟩
    cases s1 with | val s1 =>
    rcases andThen_some.1 h with ⟨e, h2, rfl⟩ | ⟨w, h2, h⟩ <;> obtain ⟨n2, r2, g2, s2⟩ := part (i2 c.2 q) c.2 q h2
    · cases r2 with
      | val => cases s2
      | err => exact ⟨n1+n2+1, _, bin_up (aeq (more g1 (by omega)) (aerr (more g2 (by omega))))⟩
    cases s2 with | val s2 => exact ⟨n1+n2+1, _, bin_up (aeq (more g1 (by omega)) (aeq (more g2 (by omega)) rfl))⟩

/-- Both, for programs run. -/
theorem S.run {k} {ρ ρ' : Env A} {p : Prog A} (c : closedAt k p) (q : SE k ρ ρ') :
    (∀ r, Ev ρ p r → ∃ r', Ev ρ' p r' ∧ RS S r r') ∧ (∀ r', Ev ρ' p r' → ∃ r, Ev ρ p r ∧ RS S r r') := by
  constructor
  · intro r h; obtain ⟨n, h⟩ := h.calc; obtain ⟨n', r', g, s⟩ := S.go n p (m := .inl ρ') c q h
    exact ⟨r', calc_sound _ _ _ _ g, s⟩
  · intro r h; obtain ⟨n, h⟩ := h.calc; obtain ⟨n', r', g, s⟩ := S.back n p (m := .inl ρ') c q h
    exact ⟨r', calc_sound _ _ _ _ g, s⟩
/-- And for programs read. -/
theorem S.reads {p : Prog A} (c : closedAt 0 p) (ρ : Env A) (u : Val A) :
    (∀ r, Ev ρ p r → ∃ n r', M n (rep p) u = some r' ∧ RS S r r') ∧
    (∀ n r', M n (rep p) u = some r' → ∃ r, Ev ρ p r ∧ RS S r r') := by
  constructor
  · intro r h; obtain ⟨n, h⟩ := h.calc; exact S.go n p (m := .inr u) c SL.zero h
  · intro n r h; obtain ⟨n', r', g, s⟩ := S.back n p (m := .inr u) (ρ := ρ) c SL.zero h
    exact ⟨r', calc_sound _ _ _ _ g, s⟩

/-! ## No program can tell -/
/-- Given either, every program shows the same, errors included, and comes to an end with both or
with neither. -/
structure Alike (v w : Val A) : Prop where
  shows : ∀ (P : Prog A) (q : Plain A), closedAt 1 P → (Ev (.cons v .nil) P q.res ↔ Ev (.cons w .nil) P q.res)
  ends : ∀ P : Prog A, closedAt 1 P → ((∃ r, Ev (.cons v .nil) P r) ↔ ∃ r, Ev (.cons w .nil) P r)
theorem Alike.refl (v : Val A) : Alike v v := ⟨fun _ _ _ => .rfl, fun _ _ => .rfl⟩
theorem Alike.symm {v w : Val A} (h : Alike v w) : Alike w v := ⟨fun P d c => (h.1 P d c).symm, fun P c => (h.2 P c).symm⟩
theorem Alike.trans {u v w : Val A} (h : Alike u v) (k : Alike v w) : Alike u w :=
  ⟨fun P d c => (h.1 P d c).trans (k.1 P d c), fun P c => (h.2 P c).trans (k.2 P c)⟩
theorem RS.plain {r r' : Res A} (h : RS S r r') (q : Plain A) : r = q.res ↔ r' = q.res := by
  cases h <;> cases q <;> simp only [Plain.res, Res.val.injEq, Res.err.injEq, Err.notFn.injEq, Err.notPair.injEq,
    Err.notAtom.injEq, Err.notTruth.injEq, reduceCtorEq] <;> exact S.data_iff (by assumption) _
/-- What is seen of a value does not hang on what stands after it. -/
theorem S.seen {v w : Val A} (s : S v w) (ρ ρ' : Env A) {P : Prog A} (c : closedAt 1 P) :
    (∀ q : Plain A, Ev (.cons v ρ) P q.res ↔ Ev (.cons w ρ') P q.res) ∧
    ((∃ r, Ev (.cons v ρ) P r) ↔ ∃ r, Ev (.cons w ρ') P r) := by
  obtain ⟨f, b⟩ := S.run c (SE.cons s (SE.zero (ρ := ρ) (ρ' := ρ')))
  refine ⟨fun q => ⟨fun h => ?_, fun h => ?_⟩, fun ⟨r, h⟩ => ?_, fun ⟨r, h⟩ => ?_⟩
  · obtain ⟨r', a, t⟩ := f _ h; rwa [(t.plain q).1 rfl] at a
  · obtain ⟨r', a, t⟩ := b _ h; rwa [(t.plain q).2 rfl] at a
  · obtain ⟨r', a, _⟩ := f _ h; exact ⟨r', a⟩
  · obtain ⟨r', a, _⟩ := b _ h; exact ⟨r', a⟩
theorem S.alike {v w : Val A} (s : S v w) : Alike v w := ⟨fun _ q c => (s.seen _ _ c).1 q, fun _ c => (s.seen _ _ c).2⟩
theorem RS.trans {r s t : Res A} (h : RS Alike r s) (k : RS Alike s t) : RS Alike r t := by
  cases h <;> cases k <;> constructor <;> exact Alike.trans (by assumption) (by assumption)
theorem RS.refl (r : Res A) : RS Alike r r := by
  rcases r with v | _ | v | v | v | v <;> constructor <;> exact Alike.refl _

/-- **The interpreter is right about every closed program, whatever it comes to**: a value like the
program's own, or the same error with something like at fault. -/
theorem interp_alike {p : Prog A} (c : closedAt 0 p) :
    (∀ r, Ev .nil p r → ∃ r', Ev .nil (interp p) r' ∧ RS Alike r r') ∧
    (∀ r', Ev .nil (interp p) r' → ∃ r, Ev .nil p r ∧ RS Alike r r') := by
  constructor
  · intro r h; obtain ⟨n, r', a, s⟩ := (S.reads c .nil (.atom Truth.ff)).1 r h
    exact ⟨r', calc_sound (n+1) _ _ _ ((interp_calc n p).trans a), s.map fun _ _ => S.alike⟩
  · intro r' h; obtain ⟨n, h⟩ := h.calc
    obtain ⟨r, a, s⟩ := (S.reads c .nil (.atom Truth.ff)).2 n r' ((interp_calc n p).symm.trans (calc_mono (by omega) h))
    exact ⟨r, a, s.map fun _ _ => S.alike⟩
/-- And so to any height. -/
theorem tower_alike {p : Prog A} (c : closedAt 0 p) : ∀ n,
    (∀ r, Ev .nil p r → ∃ r', Ev .nil (tower n p) r' ∧ RS Alike r r') ∧
    (∀ r', Ev .nil (tower n p) r' → ∃ r, Ev .nil p r ∧ RS Alike r r')
  | 0 => ⟨fun r h => ⟨r, h, .refl r⟩, fun r h => ⟨r, h, .refl r⟩⟩
  | n+1 => by
    obtain ⟨a, b⟩ := tower_alike c n; obtain ⟨a', b'⟩ := interp_alike (tower_closed c n)
    constructor
    · intro r h; obtain ⟨_, h, s⟩ := a r h; obtain ⟨x, h, t⟩ := a' _ h; exact ⟨x, h, s.trans t⟩
    · intro r h; obtain ⟨_, h, t⟩ := b' r h; obtain ⟨x, h, s⟩ := b _ h; exact ⟨x, h, s.trans t⟩

/-! ## Calls -/
/-- Calling `f` on `w` gives `r`, a value or an error. -/
def App (f w : Val A) (r : Res A) : Prop := Ev (.cons w (.cons f .nil)) (.app (.var 1) (.var 0)) r
theorem App.one {f w : Val A} {r r'} (h : App f w r) (k : App f w r') : r = r' := Ev.one h k
theorem app_val {ρ : Env A} {a b : Prog A} {f w} (h : Ev ρ a (.val f)) (k : Ev ρ b (.val w)) {r} :
    Ev ρ (.app a b) r ↔ App f w r := by
  have mv : ∀ {ρ ρ' : Env A} {a b a' b' : Prog A} {r}, Ev ρ a (.val f) → Ev ρ b (.val w) → Ev ρ' a' (.val f) → Ev ρ' b' (.val w) →
      Ev ρ (.app a b) r → Ev ρ' (.app a' b') r := by
    intro ρ ρ' a b a' b' r h k h' k' e
    cases e with
    | app x y z => cases Ev.one h x; cases Ev.one k y; exact .app h' k' z
    | app_e1 x => cases Ev.one h x
    | app_e2 _ y => cases Ev.one k y
    | app_no x y n => cases Ev.one h x; exact .app_no h' k' n
  have v0 : Ev (.cons w (.cons f .nil)) (.var 0) (.val w) := .var (n := 0)
  have v1 : Ev (.cons w (.cons f .nil)) (.var 1) (.val f) := .var (n := 1)
  exact ⟨mv h k v1 v0, mv v1 v0 h k⟩
theorem app_fn {b : Prog A} {ρ : Env A} {w r} : App (.fn b ρ) w r ↔ Ev (.cons w ρ) b r := by
  constructor
  · intro h
    have v0 : Ev (.cons w (.cons (.fn b ρ) .nil)) (.var 0) (.val w) := .var (n := 0)
    have v1 : Ev (.cons w (.cons (.fn b ρ) .nil)) (.var 1) (.val (.fn b ρ)) := .var (n := 1)
    cases h with
    | app x y z => cases Ev.one v1 x; cases Ev.one v0 y; exact z
    | app_e1 x => cases Ev.one v1 x
    | app_e2 _ y => cases Ev.one v0 y
    | app_no x _ n => cases Ev.one v1 x; exact absurd rfl (n _ _)
  · exact fun h => .app (.var (n := 1)) (.var (n := 0)) h
theorem S.app {f f' w w' : Val A} (s : S f f') (t : S w w') :
    (∀ r, App f w r → ∃ r', App f' w' r' ∧ RS S r r') ∧ (∀ r', App f' w' r' → ∃ r, App f w r ∧ RS S r r') :=
  S.run (k := 2) ⟨by simp [closedAt], by simp [closedAt]⟩ (.cons t (.cons s .zero))

/-- Some closed program comes to it. -/
def Made (v : Val A) : Prop := ∃ p, closedAt 0 p ∧ Ev .nil p (.val v)
theorem Made.self {v : Val A} : Made v → S v v := by
  rintro ⟨p, c, h⟩; obtain ⟨w, k, s⟩ := (S.run c (SE.zero (ρ := .nil) (ρ' := .nil))).1 _ h; cases h.one k; cases s; assumption
/-- Like results: like values, or an error both. A program can see no more of an error than that it
is one, for with it the program is over. -/
inductive LR : Res A → Res A → Prop
  | val {v w} : Alike v w → LR (.val v) (.val w)
  | err {e e'} : LR (.err e) (.err e')
theorem LR.of {r r' : Res A} (h : RS S r r') : LR r r' := by cases h <;> first | exact .err | exact .val (S.alike (by assumption))
theorem LR.symm {r r' : Res A} (h : LR r r') : LR r' r := by cases h with | err => exact .err | val h => exact .val h.symm
theorem LR.trans {r s t : Res A} (h : LR r s) (k : LR s t) : LR r t := by
  cases h <;> cases k <;> first | exact .err | exact .val (Alike.trans (by assumption) (by assumption))
theorem closed_up : ∀ {p : Prog A} {j k}, j ≤ k → closedAt j p → closedAt k p := by
  intro p
  induction p with
  | quote => exact fun _ _ => trivial
  | var => exact fun h c => Nat.lt_of_lt_of_le c h
  | lam b i => exact fun h c => i (Nat.succ_le_succ h) c
  | app _ _ i j => exact fun h c => ⟨i h c.1, j h c.2⟩
  | bin _ _ _ i j => exact fun h c => ⟨i h c.1, j h c.2⟩
  | un _ _ i => exact fun h c => i h c
  | ite _ _ _ i j l => exact fun h c => ⟨i h c.1, j h c.2.1, l h c.2.2⟩

/-- A program with one variable, given like values, comes to like results. -/
theorem thru {C : Prog A} (c : closedAt 1 C) {v v'} {r : Res A} (a : Alike v v') (sv : S v v) (sv' : S v' v')
    (h : Ev (.cons v .nil) C r) : ∃ r', Ev (.cons v' .nil) C r' ∧ LR r r' := by
  obtain ⟨r', h'⟩ := (a.2 C c).1 ⟨r, h⟩
  refine ⟨r', h', ?_⟩
  -- whether it is an error can be seen
  have err : ∀ {v v' : Val A} {e w}, Alike v v' → Ev (.cons v .nil) C (.err e) → Ev (.cons v' .nil) C (.val w) → False := by
    intro v v' e w a h h'
    have k := (a.1 (.app (.lam (.quote (.atom Truth.tt))) C) (.val (.atom Truth.tt)) ⟨trivial, c⟩).2 (.app .lam h' .quote)
    cases Ev.one k (.app_e2 .lam h)
  cases r with
  | err e => cases r' with | err => exact .err | val => exact (err a h h').elim
  | val r =>
  cases r' with
  | err => exact (err a.symm h' h).elim
  | val r' =>
  have self : ∀ {v r}, S v v → Ev (.cons v .nil) C (.val r) → S r r := by
    intro v r s h
    obtain ⟨x, k, t⟩ := (S.run c (SE.cons s (SE.zero (ρ := .nil) (ρ' := .nil)))).1 _ h; cases h.one k; cases t; assumption
  have s := self sv h; have s' := self sv' h'
  have join : ∀ {v r x} {P : Prog A}, Ev (.cons v .nil) C (.val r) →
      (Ev (.cons v .nil) (.app (.lam P) C) x ↔ Ev (.cons r (.cons v .nil)) P x) :=
    fun h => (app_val .lam h).trans app_fn
  refine .val ⟨fun P d e => ?_, fun P e => ?_⟩
  · have q : closedAt 1 (.app (.lam P) C) := ⟨closed_up (by omega) e, c⟩
    exact ((s.seen _ _ e).1 d).trans ((join h).symm.trans ((a.1 _ d q).trans ((join h').trans ((s'.seen _ _ e).1 d))))
  · have q : closedAt 1 (.app (.lam P) C) := ⟨closed_up (by omega) e, c⟩
    exact ((s.seen _ _ e).2).trans ((exists_congr fun _ => join h).symm.trans
      ((a.2 _ q).trans ((exists_congr fun _ => join h').trans ((s'.seen _ _ e).2))))
theorem closed_any {p : Prog A} (c : closedAt 0 p) {v} (h : Ev .nil p (.val v)) (ρ : Env A) : ∃ w, Ev ρ p (.val w) ∧ S v w := by
  obtain ⟨r, k, s⟩ := (S.run c (SE.zero (ρ := .nil) (ρ' := ρ))).1 _ h; cases s; exact ⟨_, k, by assumption⟩
/-- **Calls respect likeness.** -/
theorem app_alike {f f' w w' : Val A} {r} (mf : Made f) (mf' : Made f') (mw : Made w) (mw' : Made w')
    (a : Alike f f') (b : Alike w w') (h : App f w r) : ∃ r', App f' w' r' ∧ LR r r' := by
  -- first the function is changed, then what it is called on
  obtain ⟨r1, h1, a1⟩ : ∃ r', App f' w r' ∧ LR r r' := by
    obtain ⟨q, cq, hq⟩ := id mw
    obtain ⟨w1, k1, s1⟩ := closed_any cq hq (.cons f .nil)
    obtain ⟨w2, k2, s2⟩ := closed_any cq hq (.cons f' .nil)
    obtain ⟨r1, h1, t1⟩ := (S.app mf.self s1).1 r h
    obtain ⟨r2, h2, a2⟩ := thru (C := .app (.var 0) q) ⟨Nat.zero_lt_one, closed_up (Nat.zero_le _) cq⟩ a mf.self mf'.self
      ((app_val (.var (n := 0)) k1).2 h1)
    obtain ⟨r3, h3, t3⟩ := (S.app mf'.self s2).2 _ ((app_val (.var (n := 0)) k2).1 h2)
    exact ⟨r3, h3, (LR.of t1).trans (a2.trans (LR.of t3).symm)⟩
  obtain ⟨q, cq, hq⟩ := id mf'
  obtain ⟨g1, k1, s1⟩ := closed_any cq hq (.cons w .nil)
  obtain ⟨g2, k2, s2⟩ := closed_any cq hq (.cons w' .nil)
  obtain ⟨x1, h1, t1⟩ := (S.app s1 mw.self).1 _ h1
  obtain ⟨x2, h2, a2⟩ := thru (C := .app q (.var 0)) ⟨closed_up (Nat.zero_le _) cq, Nat.zero_lt_one⟩ b mw.self mw'.self
    ((app_val k1 (.var (n := 0))).2 h1)
  obtain ⟨x3, h3, t3⟩ := (S.app s2 mw'.self).2 _ ((app_val k2 (.var (n := 0))).1 h2)
  exact ⟨x3, h3, a1.trans ((LR.of t1).trans (a2.trans (LR.of t3).symm))⟩

/-- **The values have `K` and `S`**: a partial combinatory algebra, where an error is no value. -/
theorem has_k : ∃ k : Val A, Made k ∧ ∀ x, ∃ kx, App k x (.val kx) ∧ ∀ y r, App kx y r ↔ r = .val x := by
  refine ⟨_, ⟨.lam (.lam (.var 1)), by simp [closedAt], .lam⟩, fun x => ⟨_, app_fn.2 .lam, fun y r => app_fn.trans ⟨?_, ?_⟩⟩⟩
  · exact fun h => Ev.one h (.var (n := 1))
  · rintro rfl; exact .var (n := 1)
theorem has_s : ∃ s : Val A, Made s ∧ ∀ f, ∃ sf, App s f (.val sf) ∧ ∀ g, ∃ sg, App sf g (.val sg) ∧
    ∀ x r, App sg x (.val r) ↔ ∃ a b, App f x (.val a) ∧ App g x (.val b) ∧ App a b (.val r) := by
  refine ⟨_, ⟨.lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))))), by simp [closedAt], .lam⟩,
    fun f => ⟨_, app_fn.2 .lam, fun g => ⟨_, app_fn.2 .lam, fun x r => app_fn.trans ⟨?_, ?_⟩⟩⟩⟩
  · intro h
    cases h with | app h1 h2 h3 =>
    exact ⟨_, _, (app_val (.var (n := 2)) (.var (n := 0))).1 h1, (app_val (.var (n := 1)) (.var (n := 0))).1 h2, app_fn.2 h3⟩
  · rintro ⟨a, b, h1, h2, h3⟩
    exact (app_val ((app_val (.var (n := 2)) (.var (n := 0))).2 h1) ((app_val (.var (n := 1)) (.var (n := 0))).2 h2)).2 h3

/-! ## From text to value -/
/-- `t` is the text of a closed program for `v`. -/
def Text (t : Data A) (v : Val A) : Prop := ∃ p w, t = rep p ∧ closedAt 0 p ∧ Ev .nil p (.val w) ∧ Alike v w
def reader : Prog A := .app (.lam (.lam (call (.var 1) (.var 0) falseP))) self
def readerV : Val A := .fn (call (.var 1) (.var 0) falseP) (.cons selfV' .nil)
theorem reader_made : Made (readerV (A := A)) :=
  ⟨reader, by simp [reader, self, body, is', call, falseP, closedAt], .app .lam .lam .lam⟩
theorem reader_M {t : Data A} {r} : App readerV t.toVal r ↔ ∃ n, M n t (.atom Truth.ff) = some r := by
  have e : ∀ n, calc' (n+1) (.cons t.toVal (.cons selfV' .nil)) (call (.var 1) (.var 0) falseP) = M n t (.atom Truth.ff) :=
    fun n => call_eq rfl rfl rfl
  refine app_fn.trans ⟨fun h => ?_, fun ⟨n, h⟩ => calc_sound (n+1) _ _ _ ((e n).trans h)⟩
  obtain ⟨n, h⟩ := h.calc; exact ⟨n, (e n).symm.trans (calc_mono (by omega) h)⟩
/-- **From text to value there is a program.** -/
theorem read_text {t : Data A} {v} (h : Text t v) : ∃ r, App readerV t.toVal (.val r) ∧ Alike v r := by
  obtain ⟨p, w, rfl, c, h, a⟩ := h
  obtain ⟨n, r, h, s⟩ := (S.reads c .nil (.atom Truth.ff)).1 _ h
  cases s with | val s => exact ⟨_, reader_M.2 ⟨n, h⟩, a.trans s.alike⟩
/-- And it gives nothing else. -/
theorem read_only {p : Prog A} {r} (c : closedAt 0 p) (h : App readerV (rep p).toVal r) :
    ∃ r0, Ev .nil p r0 ∧ RS Alike r0 r := by
  obtain ⟨n, h⟩ := reader_M.1 h; obtain ⟨v, h, s⟩ := (S.reads c .nil (.atom Truth.ff)).2 n r h
  exact ⟨v, h, s.map fun _ _ => S.alike⟩

/-! ## None from value to text -/
open Kamea.Closed in
def bot : Val A := .fn Loop .nil
mutual
/-- The function that never answers lies below everything but the pairs. -/
inductive Le : Val A → Val A → Prop
  | bot {ρ v} : (∀ x y, v ≠ .pair x y) → Le (.fn Closed.Loop ρ) v
  | atom {a} : Le (.atom a) (.atom a)
  | pair {x y x' y'} : Le x x' → Le y y' → Le (.pair x y) (.pair x' y')
  | fn {b ρ ρ'} : LeE ρ ρ' → Le (.fn b ρ) (.fn b ρ')
inductive LeE : Env A → Env A → Prop
  | nil : LeE .nil .nil
  | cons {v w ρ ρ'} : Le v w → LeE ρ ρ' → LeE (.cons v ρ) (.cons w ρ')
end
mutual
theorem Le.refl : ∀ v : Val A, Le v v
  | .atom _ => .atom | .pair x y => .pair (Le.refl x) (Le.refl y) | .fn _ ρ => .fn (LeE.refl ρ)
theorem LeE.refl : ∀ ρ : Env A, LeE ρ ρ
  | .nil => .nil | .cons v ρ => .cons (Le.refl v) (LeE.refl ρ)
end
theorem LeE.get : ∀ {ρ ρ' : Env A}, LeE ρ ρ' → ∀ i {v}, ρ.get i = .val v → ∃ v', ρ'.get i = .val v' ∧ Le v v'
  | _, _, .nil, _, _, e => by cases e
  | _, _, .cons a _, 0, _, e => by cases e; exact ⟨_, rfl, a⟩
  | _, _, .cons _ b, i+1, _, e => LeE.get b i e
theorem Le.un {v w x : Val A} (l : Le v w) (o : Un) (h : o.on v = .val x) : ∃ y, o.on w = .val y ∧ Le x y := by
  cases l with
  | bot n =>
    cases o <;> cases h
    cases w with | pair => exact absurd rfl (n _ _) | _ => exact ⟨_, rfl, .refl _⟩
  | atom => exact ⟨x, h, .refl x⟩
  | pair a b => cases o <;> cases h <;> first | exact ⟨_, rfl, a⟩ | exact ⟨_, rfl, b⟩ | exact ⟨_, rfl, .refl _⟩
  | fn a => cases o <;> cases h; exact ⟨_, rfl, .refl _⟩
theorem Le.bin {v w v' w' x : Val A} (l : Le v w) (l' : Le v' w') (o : Bin) (h : o.on v v' = .val x) :
    ∃ y, o.on w w' = .val y ∧ Le x y := by
  cases o with
  | cons => cases h; exact ⟨_, rfl, .pair l l'⟩
  | eq =>
    cases v with
    | atom => cases v' with
      | atom => cases l; cases l'; exact ⟨x, h, .refl x⟩
      | _ => cases h
    | _ => cases h
/-- What is a value with the lesser is one with the greater. -/
theorem Le.go {ρ : Env A} {p r} (h : Ev ρ p r) : ∀ {v}, r = .val v → ∀ {ρ'}, LeE ρ ρ' → ∃ v', Ev ρ' p (.val v') ∧ Le v v' := by
  induction h with
  | quote => intro v e ρ' k; cases e; exact ⟨_, .quote, .refl _⟩
  | @var ρ n => intro v e ρ' k; obtain ⟨v', a, l⟩ := k.get n e; exact ⟨v', a ▸ .var, l⟩
  | lam => intro v e ρ' k; cases e; exact ⟨_, .lam, .fn k⟩
  | app _ _ h3 i1 i2 i3 =>
    intro v e ρ' k
    obtain ⟨f, a, l⟩ := i1 rfl k; obtain ⟨w, b, m⟩ := i2 rfl k
    cases l with
    | bot => exact (Closed.no_end h3).elim
    | fn q => obtain ⟨r, c, n⟩ := i3 e (.cons m q); exact ⟨r, .app a b c, n⟩
  | ite_no _ _ i1 i2 =>
    intro v e ρ' k; obtain ⟨_, a, l⟩ := i1 rfl k; cases l; obtain ⟨r, b, m⟩ := i2 e k; exact ⟨r, .ite_no a b, m⟩
  | ite_yes _ _ i1 i2 =>
    intro v e ρ' k; obtain ⟨_, a, l⟩ := i1 rfl k; cases l; obtain ⟨r, b, m⟩ := i2 e k; exact ⟨r, .ite_yes a b, m⟩
  | un _ i =>
    intro v e ρ' k; obtain ⟨_, a, l⟩ := i rfl k; obtain ⟨y, q, m⟩ := l.un _ e; exact ⟨y, q ▸ .un a, m⟩
  | bin _ _ i1 i2 =>
    intro v e ρ' k; obtain ⟨_, a, l⟩ := i1 rfl k; obtain ⟨_, b, l'⟩ := i2 rfl k
    obtain ⟨y, q, m⟩ := l.bin l' _ e; exact ⟨y, q ▸ .bin a b, m⟩
  | _ => intro v e; cases e
theorem Le.data : ∀ {d : Data A} {v}, Le d.toVal v → v = d.toVal
  | .atom _, _, h => by
    generalize e : (Data.atom _).toVal = g at h
    cases h <;> cases e; rfl
  | .pair _ _, _, h => by
    generalize e : (Data.pair _ _).toVal = g at h
    cases h with | pair a b => cases e; rw [Le.data a, Le.data b] | _ => cases e
/-- **What gives data on the function that never answers gives the same on every function, and on
every atom.** Only pairs can be told apart from it by an answer. -/
theorem all_the_same {q : Val A} {d : Data A} (h : App q bot (.val d.toVal)) {v : Val A} (n : ∀ x y, v ≠ .pair x y) :
    App q v (.val d.toVal) := by
  obtain ⟨r, a, l⟩ := Le.go h rfl (.cons (.bot n) (LeE.refl _)); exact l.data ▸ a
/-- **So here too no program answers whether a thing is a function**: `yes` on every function and
`no` on some atom is more than any can do. -/
theorem no_function_test (yes no : Data A) (ne : yes ≠ no) (a : A) : ¬ ∃ q : Val A,
    (∀ b ρ, App q (.fn b ρ) (.val yes.toVal)) ∧ App q (.atom a) (.val no.toVal) := by
  rintro ⟨q, h, k⟩
  have e := (all_the_same (h Closed.Loop .nil) (v := .atom a) (by simp)).one k
  have inj : ∀ {d d' : Data A}, d.toVal = d'.toVal → d = d' := by
    intro d
    induction d with
    | atom => intro d' h; cases d' <;> cases h; rfl
    | pair x y i j => intro d' h; cases d' with | atom => cases h | pair => injection h with h1 h2; rw [i h1, j h2]
  exact ne (inj (Res.val.inj e))
/-- Though from outside it can be seen: asked if it is the same as itself, an atom gives an answer
and a function an error. -/
theorem seen_outside (a : A) (b : Prog A) (ρ : Env A) : Ev (.cons (.atom a) .nil) (.bin .eq (.var 0) (.var 0)) (.val (truth true)) ∧
    Ev (.cons (.fn b ρ) .nil) (.bin .eq (.var 0) (.var 0)) (.err (.notAtom (.fn b ρ))) := by
  constructor
  · have v : Ev (.cons (.atom a) .nil) (.var 0) (.val (.atom a)) := .var (n := 0)
    simpa [Bin.on] using Ev.bin (o := .eq) v v
  · have v : Ev (.cons (.fn b ρ) .nil) (.var 0) (.val (.fn b ρ)) := .var (n := 0)
    exact .bin (o := .eq) v v
/-- **No program writes values down.** -/
theorem no_writing : ¬ ∃ q : Val A, ∀ v, Made v → ∃ t : Data A, App q v (.val t.toVal) ∧ Text t v := by
  rintro ⟨q, h⟩
  obtain ⟨t, a, x⟩ := h bot ⟨.lam Closed.Loop, by simp [Closed.Loop, closedAt], .lam⟩
  obtain ⟨t', a', x'⟩ := h (.atom Truth.tt) ⟨.quote (.atom Truth.tt), trivial, .quote⟩
  obtain ⟨r, k, l⟩ := read_text x
  obtain ⟨r', k', l'⟩ := read_text x'
  have e := (all_the_same a (v := .atom Truth.tt) (by simp)).one a'
  rw [← Res.val.inj e] at k'; cases k.one k'
  have z := (l.trans l'.symm).1 (.var 0) (.val (.atom Truth.tt)) Nat.zero_lt_one
  cases Ev.one (z.2 (.var (n := 0))) (.var (n := 0))

/-! ## What the two sides keep -/
/-- Data is written down by a program, and `quote` is all it takes. -/
theorem data_written : ∃ g : Val A, Made g ∧ ∀ d : Data A, App g d.toVal (.val (rep (.quote d)).toVal) ∧ Text (rep (.quote d)) d.toVal :=
  ⟨_, ⟨.lam (.bin .cons (.quote (nm .quote)) (.var 0)), ⟨trivial, Nat.zero_lt_one⟩, .lam⟩, fun d =>
    have v : Ev (.cons d.toVal .nil) (.var 0) (.val d.toVal) := .var (n := 0)
    ⟨app_fn.2 (.bin (o := .cons) .quote v), _, _, rfl, trivial, .quote, .refl _⟩⟩
theorem text_call {t u : Data A} {f w r} (mf : Made f) (mw : Made w) (a : Text t f) (b : Text u w) (h : App f w (.val r)) :
    Text (.pair (nm .app) (.pair t u)) r := by
  obtain ⟨p, f', rfl, c, k, a⟩ := a; obtain ⟨q, w', rfl, e, l, b⟩ := b
  obtain ⟨r', h, z⟩ := app_alike mf ⟨p, c, k⟩ mw ⟨q, e, l⟩ a b h
  cases z with | val z => exact ⟨.app p q, _, rfl, ⟨c, e⟩, (app_val k l).2 h, z⟩
/-- Texts run on data give what calls on the value read from them give. -/
theorem run_text {p : Prog A} (c : closedAt 0 p) (d d' : Data A) :
    (∃ f, Ev .nil p (.val f) ∧ App f d.toVal (.val d'.toVal)) ↔
    ∃ f, App readerV (rep p).toVal (.val f) ∧ App f d.toVal (.val d'.toVal) := by
  have sd : S d.toVal d.toVal := Made.self ⟨.quote d, trivial, .quote⟩
  constructor
  · rintro ⟨f, h, k⟩
    obtain ⟨n, _, h, s⟩ := (S.reads c .nil (.atom Truth.ff)).1 _ h
    cases s with | val s =>
    obtain ⟨r, k, z⟩ := (S.app s sd).1 _ k
    exact ⟨_, reader_M.2 ⟨n, h⟩, by rwa [(z.plain (.val d')).1 rfl] at k⟩
  · rintro ⟨g, h, k⟩
    obtain ⟨n, h⟩ := reader_M.1 h; obtain ⟨_, h, s⟩ := (S.reads c .nil (.atom Truth.ff)).2 n _ h
    cases s with | val s =>
    obtain ⟨r, k, z⟩ := (S.app s sd).2 _ k
    exact ⟨_, h, by rwa [(z.plain (.val d')).2 rfl] at k⟩

/-- `q` reads `R`: called on what `R` writes for a value, it gives the value. -/
def Reads (q : Val A) (R : Data A → Val A → Prop) : Prop := ∀ t v, R t v → ∃ r, App q t.toVal (.val r) ∧ Alike v r
/-- **Every way of writing values as data that some program can read goes over into text**, by a
program. -/
theorem most_general {q : Val A} (m : Made q) {R : Data A → Val A → Prop} (h : Reads q R) :
    ∃ g, Made g ∧ ∀ t v, R t v → ∃ t' : Data A, App g t.toVal (.val t'.toVal) ∧ Text t' v := by
  obtain ⟨p, c, k⟩ := m
  refine ⟨_, ⟨.lam (.bin .cons (.quote (nm .app)) (.bin .cons (.quote (rep p)) (.bin .cons (.quote (nm .quote)) (.var 0)))),
    ⟨trivial, trivial, trivial, Nat.zero_lt_one⟩, .lam⟩, fun t v a => ?_⟩
  obtain ⟨r, e, z⟩ := h t v a
  exact ⟨rep (.app p (.quote t)),
    app_fn.2 (.bin (o := .cons) .quote (.bin (o := .cons) .quote (.bin (o := .cons) .quote (.var (n := 0))))),
    _, _, rfl, ⟨c, trivial⟩, (app_val k .quote).2 e, z⟩
theorem text_read : Reads (readerV (A := A)) Text := fun _ _ => read_text

#print axioms interp_alike
#print axioms tower_alike
#print axioms app_alike
#print axioms has_s
#print axioms read_only
#print axioms no_function_test
#print axioms no_writing
#print axioms data_written
#print axioms text_call
#print axioms run_text
#print axioms most_general
end Kamea.Lisp.Values
