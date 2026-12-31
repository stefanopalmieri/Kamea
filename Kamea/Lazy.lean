import Kamea.Settled

/-! # The short interpreter does not settle the language
That an interpreter in its own language is ambiguous is Reynolds's remark (1972, 1998). Here it is a theorem
about one interpreter. On a machine that puts off every argument, the short interpreter agrees with the machine about
every closed program (`short_agrees`), as it does on one that puts nothing off. But the two
machines have different languages (`not_the_same`). So its agreeing says nothing of which language
one has. The interpreter of `Settled.lean` agrees only where the language is the six forms. -/
set_option linter.unusedVariables false
namespace Kamea.Small.Settled
open Kamea.Small

abbrev L := Does lazy
theorem runs_step : ∀ (n : Nat) {j w}, runs n j = some w → runs (n+1) j = some w
  | 0, _, _, h => by cases h
  | n+1, .put _ _, _, h => h
  | n+1, .force a, w, h => by
    cases a with
    | later p ρ => exact runs_step n (j := .ev ρ p) h
    | _ => exact h
  | n+1, .ev ρ p, w, h => by
    cases p with
    | var i =>
      simp only [runs] at h; split at h
      · next a e => rw [runs, e]; exact runs_step n h
      · cases h
    | lam => exact h
    | nil => exact h
    | cons => exact h
    | app f x =>
      simp only [runs] at h; split at h
      · next b σ e => rw [runs, runs_step n e]; exact runs_step n h
      · cases h
    | split c a b =>
      simp only [runs] at h; split at h
      · next e => rw [runs, runs_step n e]; exact runs_step n h
      · next x y e => rw [runs, runs_step n e]; exact runs_step n h
      · cases h
theorem runs_mono {n m : Nat} (h : n ≤ m) {j w} (q : runs n j = some w) : runs m j = some w := by
  induction h with | refl => exact q | step _ i => exact runs_step _ i
theorem does_runs {j w} (h : L j w) : ∃ n, runs n j = some w := by
  induction h with
  | var e _ i => obtain ⟨n, i⟩ := i; exact ⟨n+1, by rw [runs, e]; exact i⟩
  | lam => exact ⟨1, rfl⟩
  | nil => exact ⟨1, rfl⟩
  | app _ d _ i1 _ i3 =>
    obtain ⟨n, i1⟩ := i1; obtain ⟨m, i3⟩ := i3
    cases d with
    | now h => exact h.elim
    | off => exact ⟨n+m+1, by rw [runs, runs_mono (by omega) i1]; exact runs_mono (by omega) i3⟩
  | cons d d' =>
    cases d with
    | now h => exact h.elim
    | off => cases d' with
      | now h => exact h.elim
      | off => exact ⟨1, rfl⟩
  | none _ _ i1 i2 =>
    obtain ⟨n, i1⟩ := i1; obtain ⟨m, i2⟩ := i2
    exact ⟨n+m+1, by rw [runs, runs_mono (by omega) i1]; exact runs_mono (by omega) i2⟩
  | some _ _ i1 i2 =>
    obtain ⟨n, i1⟩ := i1; obtain ⟨m, i2⟩ := i2
    exact ⟨n+m+1, by rw [runs, runs_mono (by omega) i1]; exact runs_mono (by omega) i2⟩
  | off _ => exact ⟨1, rfl⟩
  | now h => exact h.elim
  | fnil => exact ⟨1, rfl⟩
  | fpair => exact ⟨1, rfl⟩
  | ffn => exact ⟨1, rfl⟩
  | flater _ i => obtain ⟨n, i⟩ := i; exact ⟨n+1, i⟩
  | wvar _ h => exact h.elim
  | wnil _ h => exact h.elim
  | wpair _ h => exact h.elim
  | wfn _ h => exact h.elim
theorem L_one {j v w} (h : L j v) (k : L j w) : v = w := by
  obtain ⟨n, h⟩ := does_runs h; obtain ⟨m, k⟩ := does_runs k
  exact Option.some.inj ((runs_mono (Nat.le_max_left n m) h).symm.trans (runs_mono (Nat.le_max_right n m) k))

/-- Doing `j` comes down to doing `j'`, later on. -/
structure Jump (j j' : Job) : Prop where
  back : ∀ {w}, L j' w → L j w
  on : ∀ {N w}, runs N j = some w → ∃ m, m < N ∧ runs m j' = some w
theorem Jump.trans {i j k} (a : Jump i j) (b : Jump j k) : Jump i k :=
  ⟨fun h => a.back (b.back h), fun h => by
    obtain ⟨m, l, h⟩ := a.on h; obtain ⟨m', l', h⟩ := b.on h; exact ⟨m', by omega, h⟩⟩
section
variable {ρ σ : LEnv} {a x y : Lv} {f c p q : Prog} {i : Nat}
theorem j_app {b : Prog} (h : L (.ev ρ f) (.fn b σ)) : Jump (.ev ρ (.app f p)) (.ev (.cons (.later p ρ) σ) b) :=
  ⟨fun k => .app h (.off trivial) k, fun {N w} k => by
    cases N with
    | zero => cases k
    | succ n =>
      simp only [runs] at k; split at k
      · next e => cases L_one h (runs_does n e); exact ⟨n, by omega, k⟩
      · cases k⟩
theorem j_nil (h : L (.ev ρ c) .nil) : Jump (.ev ρ (.split c p q)) (.ev ρ p) :=
  ⟨fun k => .none h k, fun {N w} k => by
    cases N with
    | zero => cases k
    | succ n =>
      simp only [runs] at k; split at k
      · exact ⟨n, by omega, k⟩
      · next e => cases L_one h (runs_does n e)
      · cases k⟩
theorem j_pair (h : L (.ev ρ c) (.pair x y)) : Jump (.ev ρ (.split c p q)) (.ev (.cons y (.cons x ρ)) q) :=
  ⟨fun k => .some h k, fun {N w} k => by
    cases N with
    | zero => cases k
    | succ n =>
      simp only [runs] at k; split at k
      · next e => cases L_one h (runs_does n e)
      · next e => cases L_one h (runs_does n e); exact ⟨n, by omega, k⟩
      · cases k⟩
theorem j_later : Jump (.force (.later p ρ)) (.ev ρ p) :=
  ⟨.flater, fun {N w} k => by cases N with | zero => cases k | succ n => exact ⟨n, by omega, k⟩⟩
theorem j_var (h : ρ.get i = some a) : Jump (.ev ρ (.var i)) (.force a) :=
  ⟨.var h, fun {N w} k => by
    cases N with
    | zero => cases k
    | succ n => simp only [runs, h] at k; exact ⟨n, by omega, k⟩⟩
theorem v_nil (h : ρ.get i = some a) (k : L (.force a) .nil) : Jump (.ev ρ (.split (.var i) p q)) (.ev ρ p) := j_nil (.var h k)
theorem v_pair (h : ρ.get i = some a) (k : L (.force a) (.pair x y)) :
    Jump (.ev ρ (.split (.var i) p q)) (.ev (.cons y (.cons x ρ)) q) := j_pair (.var h k)
end

/-- The interpreter itself, however long it is put off. -/
def IsSelf (s : Lv) (ρ : LEnv) : Prop := L (.force s) (.fn (.lam (.lam Small.body)) ρ)
def LEnv.len : LEnv → Nat | .nil => 0 | .cons _ ρ => ρ.len + 1
mutual
/-- What is put off in the run of a program, and what is put off for it when it is interpreted. -/
inductive Put : Lv → Lv → Prop
  | mk {p ρ x u t s ρ₀} : Holds ρ u → closedAt ρ.len p → Shows lazy t (rep p) → IsSelf s ρ₀ →
      Jump (.force x) (.ev (.cons u (.cons t (.cons s ρ₀))) Small.body) → Put (.later p ρ) x
/-- The variables, and the list the interpreter has of them. -/
inductive Holds : LEnv → Lv → Prop
  | nil {u} : L (.force u) .nil → Holds .nil u
  | cons {a ρ u x y} : L (.force u) (.pair x y) → Put a x → Holds ρ y → Holds (.cons a ρ) u
end
/-- The interpreter about to work out `p`. -/
inductive At (ρ : LEnv) (p : Prog) : LEnv → Prop
  | mk {u t s ρ₀} : Holds ρ u → closedAt ρ.len p → Shows lazy t (rep p) → IsSelf s ρ₀ → At ρ p (.cons u (.cons t (.cons s ρ₀)))
/-- An answer, and the interpreter's. -/
inductive Ans : Lv → Lv → Prop
  | nil : Ans .nil .nil
  | pair {x y x' y'} : Put x x' → Put y y' → Ans (.pair x y) (.pair x' y')
  | fn {b ρ τ} : (∀ a z, Put a z → ∃ τ', At (.cons a ρ) b τ' ∧ Jump (.ev (.cons z τ) lamB) (.ev τ' Small.body)) →
      Ans (.fn b ρ) (.fn lamB τ)

theorem Holds.via {ρ u u'} (h : Holds ρ u) (k : ∀ {w}, L (.force u) w → L (.force u') w) : Holds ρ u' := by
  cases h with | nil a => exact .nil (k a) | cons a b c => exact .cons (k a) b c
theorem Shows.via {a a' d} (h : Shows lazy a d) (k : ∀ {w}, L (.force a) w → L (.force a') w) : Shows lazy a' d := by
  cases h with | nil a => exact .nil (k a) | pair a b c => exact .pair (k a) b c
theorem Put.via {a x x'} (h : Put a x) (k : Jump (.force x') (.force x)) : Put a x' := by
  cases h with | mk a b c d e => exact .mk a b c d (k.trans e)
theorem again {τ : LEnv} {i a} (h : τ.get i = some a) : Jump (.force (.later (.var i) τ)) (.force a) := j_later.trans (j_var h)

/-- One of the interpreter's calls of itself. -/
theorem calls {τ s i j t e ρ₀ ρ p} (hs : τ.get i = some s) (h0 : IsSelf s ρ₀) (ht : τ.get j = some t)
    (sh : Shows lazy t (rep p)) (he : Holds ρ (.later e τ)) (c : closedAt ρ.len p) :
    ∃ τ', At ρ p τ' ∧ Jump (.ev τ (call (.var i) (.var j) e)) (.ev τ' Small.body) :=
  ⟨_, .mk he c (sh.via (again ht).back) ((again hs).back h0),
    j_app (.app (.app (.var hs h0) (.off trivial) .lam) (.off trivial) .lam)⟩
theorem put {τ q ρ p τ'} (a : At ρ p τ') (j : Jump (.ev τ q) (.ev τ' Small.body)) : Put (.later p ρ) (.later q τ) := by
  cases a with | mk a b c d => exact .mk a b c d (j_later.trans j)

theorem at_var : ∀ (i : Nat) {ρ τ}, At ρ (.var i) τ → ∃ a x, ρ.get i = some a ∧ Put a x ∧ Jump (.ev τ Small.body) (.force x)
  | i, ρ, _, .mk hu c sh hs => by
    cases hu with
    | nil => exact absurd c (Nat.not_lt_zero _)
    | cons f pa hr =>
    cases i with
    | zero =>
      cases sh with | pair f1 s1 s2 => cases s1 with | nil f2 => cases s2 with | nil f3 =>
      exact ⟨_, _, rfl, pa, (v_pair rfl f1).trans ((v_nil rfl f2).trans ((v_nil rfl f3).trans ((v_pair rfl f).trans (j_var rfl))))⟩
    | succ i =>
      cases sh with | pair f1 s1 s2 => cases s1 with | nil f2 =>
      have s2' : Shows lazy _ (rep (.var i)) := s2
      obtain ⟨x, y, f3⟩ : ∃ x y, L (.force _) (.pair x y) := by
        cases i <;> (cases s2 with | pair f3 _ _ => exact ⟨_, _, f3⟩)
      obtain ⟨τ', a, j⟩ := calls (τ := .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))))))))
        (i := 8) (j := 4) (e := .var 0) rfl hs rfl s2' (hr.via (again rfl).back) (Nat.lt_of_succ_lt_succ c)
      obtain ⟨b, z, e, q, k⟩ := at_var i a
      exact ⟨b, z, e, q, (v_pair rfl f1).trans ((v_nil rfl f2).trans ((v_pair rfl f3).trans ((v_pair rfl f).trans (j.trans k))))⟩
theorem at_nil {ρ τ} : At ρ .nil τ → Jump (.ev τ Small.body) (.ev τ .nil)
  | .mk hu c sh hs => by cases sh with | nil f => exact v_nil rfl f
theorem at_lam {ρ b τ} : At ρ (.lam b) τ → ∃ τ', Jump (.ev τ Small.body) (.ev τ' (.lam lamB)) ∧ Ans (.fn b ρ) (.fn lamB τ')
  | .mk hu c sh hs => by
    cases sh with | pair f1 s1 s2 => cases s1 with | pair f2 s3 s4 => cases s3 with | nil f3 => cases s4 with | nil f4 =>
    refine ⟨_, (v_pair rfl f1).trans ((v_pair rfl f2).trans (v_nil rfl f4)), .fn fun a z q => ?_⟩
    exact calls (i := 7) (j := 3) rfl hs rfl s2 (.cons (.flater (.cons (.off trivial) (.off trivial)))
      (q.via (again rfl)) (hu.via (again rfl).back)) c
theorem at_app' {ρ f x τ} : At ρ (.app f x) τ → ∃ τ' F X τ1 τ2, Jump (.ev τ Small.body) (.ev τ' (.app F X)) ∧
    At ρ f τ1 ∧ Jump (.ev τ' F) (.ev τ1 Small.body) ∧ At ρ x τ2 ∧ Jump (.ev τ' X) (.ev τ2 Small.body)
  | .mk hu c sh hs => by
    cases sh with | pair f1 s1 s2 => cases s1 with | pair f2 s3 s4 => cases s4 with | pair f3 s5 s6 => cases s6 with | nil f4 =>
    cases s2 with | pair f5 s7 s8 =>
    obtain ⟨τ1, a1, j1⟩ := calls (i := 10) (j := 1) (e := .var 8) (τ := .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))))))))))
      rfl hs rfl s7 (hu.via (again rfl).back) c.1
    obtain ⟨τ2, a2, j2⟩ := calls (i := 10) (j := 0) (e := .var 8) (τ := .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))))))))))
      rfl hs rfl s8 (hu.via (again rfl).back) c.2
    exact ⟨_, _, _, τ1, τ2, (v_pair rfl f1).trans ((v_pair rfl f2).trans ((v_pair rfl f3).trans ((v_nil rfl f4).trans (v_pair rfl f5)))), a1, j1, a2, j2⟩
theorem at_cons' {ρ f x τ} : At ρ (.cons f x) τ → ∃ τ' F X τ1 τ2, Jump (.ev τ Small.body) (.ev τ' (.cons F X)) ∧
    At ρ f τ1 ∧ Jump (.ev τ' F) (.ev τ1 Small.body) ∧ At ρ x τ2 ∧ Jump (.ev τ' X) (.ev τ2 Small.body)
  | .mk hu c sh hs => by
    cases sh with | pair f1 s1 s2 => cases s1 with | pair f2 s3 s4 => cases s4 with | pair f3 s5 s6 => cases s6 with | pair f4 s9 s10 =>
    cases s10 with | nil f6 => cases s2 with | pair f5 s7 s8 =>
    obtain ⟨τ1, a1, j1⟩ := calls (i := 12) (j := 1) (e := .var 10) (τ := .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))))))))))))
      rfl hs rfl s7 (hu.via (again rfl).back) c.1
    obtain ⟨τ2, a2, j2⟩ := calls (i := 12) (j := 0) (e := .var 10) (τ := .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))))))))))))
      rfl hs rfl s8 (hu.via (again rfl).back) c.2
    exact ⟨_, _, _, τ1, τ2, (v_pair rfl f1).trans ((v_pair rfl f2).trans ((v_pair rfl f3).trans ((v_pair rfl f4).trans
      ((v_nil rfl f6).trans (v_pair rfl f5))))), a1, j1, a2, j2⟩
theorem at_split' {ρ q n p τ} : At ρ (.split q n p) τ → ∃ τ' C N P τ1 τ2, Jump (.ev τ Small.body) (.ev τ' (.split C N P)) ∧
    At ρ q τ1 ∧ Jump (.ev τ' C) (.ev τ1 Small.body) ∧ At ρ n τ2 ∧ Jump (.ev τ' N) (.ev τ2 Small.body) ∧
    ∀ {a b x y}, Put a x → Put b y → ∃ τ3, At (.cons b (.cons a ρ)) p τ3 ∧ Jump (.ev (.cons y (.cons x τ')) P) (.ev τ3 Small.body)
  | .mk hu c sh hs => by
    cases sh with | pair f1 s1 s2 => cases s1 with | pair f2 s3 s4 => cases s4 with | pair f3 s5 s6 => cases s6 with | pair f4 s9 s10 =>
    cases s10 with | pair f6 s11 s12 => cases s2 with | pair f5 s7 s8 => cases s8 with | pair f7 s13 s14 =>
    obtain ⟨τ1, a1, j1⟩ := calls (i := 16) (j := 3) (e := .var 14) (τ := .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))))))))))))))))
      rfl hs rfl s7 (hu.via (again rfl).back) c.1
    obtain ⟨τ2, a2, j2⟩ := calls (i := 16) (j := 1) (e := .var 14) (τ := .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))))))))))))))))
      rfl hs rfl s13 (hu.via (again rfl).back) c.2.1
    refine ⟨_, _, _, _, τ1, τ2, (v_pair rfl f1).trans ((v_pair rfl f2).trans ((v_pair rfl f3).trans ((v_pair rfl f4).trans
      ((v_pair rfl f6).trans ((v_pair rfl f5).trans (v_pair rfl f7)))))), a1, j1, a2, j2, fun {a b x y} pa pb => ?_⟩
    exact calls (i := 18) (j := 2) rfl hs rfl s14 (.cons (.flater (.cons (.off trivial) (.off trivial))) (pb.via (again rfl))
      (.cons (.flater (.cons (.off trivial) (.off trivial))) (pa.via (again rfl)) (hu.via (again rfl).back))) c.2.2

/-- What the machine comes to, it comes to through the interpreter. -/
theorem through {j w} (h : L j w) : match j with
    | .ev ρ p => ∀ τ, At ρ p τ → ∃ w', L (.ev τ Small.body) w' ∧ Ans w w'
    | .force a => ∀ x, Put a x → ∃ w', L (.force x) w' ∧ Ans w w'
    | .put _ _ => True := by
  induction h with
  | var e _ i =>
    intro τ a; obtain ⟨b, x, e', q, j⟩ := at_var _ a; cases e.symm.trans e'
    obtain ⟨w', h, z⟩ := i x q; exact ⟨w', j.back h, z⟩
  | lam => intro τ a; obtain ⟨τ', j, z⟩ := at_lam a; exact ⟨_, j.back .lam, z⟩
  | nil => intro τ a; exact ⟨_, (at_nil a).back .nil, .nil⟩
  | app _ d _ i1 _ i3 =>
    intro τ a; obtain ⟨τ', F, X, τ1, τ2, j, a1, j1, a2, j2⟩ := at_app' a
    cases d with
    | now h => exact h.elim
    | off =>
      obtain ⟨g, hg, z⟩ := i1 τ1 a1
      cases z with | fn z =>
      obtain ⟨τ3, a3, j3⟩ := z _ _ (put a2 j2)
      obtain ⟨w', h, z⟩ := i3 τ3 a3
      exact ⟨w', j.back (.app (j1.back hg) (.off trivial) (j3.back h)), z⟩
  | cons d d' =>
    intro τ a; obtain ⟨τ', F, X, τ1, τ2, j, a1, j1, a2, j2⟩ := at_cons' a
    cases d with
    | now h => exact h.elim
    | off => cases d' with
      | now h => exact h.elim
      | off => exact ⟨_, j.back (.cons (.off trivial) (.off trivial)), .pair (put a1 j1) (put a2 j2)⟩
  | none _ _ i1 i2 =>
    intro τ a; obtain ⟨τ', C, N, P, τ1, τ2, j, a1, j1, a2, j2, _⟩ := at_split' a
    obtain ⟨g, hg, z⟩ := i1 τ1 a1; cases z
    obtain ⟨w', h, z⟩ := i2 τ2 a2; exact ⟨w', j.back (.none (j1.back hg) (j2.back h)), z⟩
  | some _ _ i1 i2 =>
    intro τ a; obtain ⟨τ', C, N, P, τ1, τ2, j, a1, j1, _, _, H⟩ := at_split' a
    obtain ⟨g, hg, z⟩ := i1 τ1 a1
    cases z with | pair p1 p2 =>
    obtain ⟨τ3, a3, j3⟩ := H p1 p2
    obtain ⟨w', h, z⟩ := i2 τ3 a3; exact ⟨w', j.back (.some (j1.back hg) (j3.back h)), z⟩
  | off _ => trivial
  | now _ _ _ => trivial
  | fnil => intro x q; cases q
  | fpair => intro x q; cases q
  | ffn => intro x q; cases q
  | flater _ i => intro x q; cases q with | mk a b c d j => obtain ⟨w', h, z⟩ := i _ (.mk a b c d); exact ⟨w', j.back h, z⟩
  | wvar _ h => exact h.elim
  | wnil _ h => exact h.elim
  | wpair _ h => exact h.elim
  | wfn _ h => exact h.elim
/-- And what the interpreter comes to, the machine comes to by itself. -/
theorem backs : ∀ (N : Nat) {ρ p τ w'}, At ρ p τ → runs N (.ev τ Small.body) = some w' → ∃ w, L (.ev ρ p) w ∧ Ans w w' := by
  intro N
  induction N using Nat.strongRecOn with | ind N ih =>
  intro ρ p τ w' a h
  cases p with
  | var i =>
    obtain ⟨b, x, e, q, j⟩ := at_var _ a; obtain ⟨m, l, h⟩ := j.on h
    cases q with | mk a b c d j =>
    obtain ⟨m', l', h⟩ := j.on h
    obtain ⟨w, k, z⟩ := ih m' (by omega) (.mk a b c d) h; exact ⟨w, .var e (.flater k), z⟩
  | lam b => obtain ⟨τ', j, z⟩ := at_lam a; cases L_one (runs_does _ h) (j.back .lam); exact ⟨_, .lam, z⟩
  | nil => cases L_one (runs_does _ h) ((at_nil a).back .nil); exact ⟨_, .nil, .nil⟩
  | app f x =>
    obtain ⟨τ', F, X, τ1, τ2, j, a1, j1, a2, j2⟩ := at_app' a
    obtain ⟨m, l, h⟩ := j.on h
    cases m with | zero => cases h | succ m =>
    simp only [runs] at h; split at h
    · next b σ e =>
      obtain ⟨m1, l1, e⟩ := j1.on e
      obtain ⟨g, k, z⟩ := ih m1 (by omega) a1 e
      cases z with | fn z =>
      obtain ⟨τ3, a3, j3⟩ := z _ _ (put a2 j2)
      obtain ⟨m3, l3, h⟩ := j3.on h
      obtain ⟨w, k', z⟩ := ih m3 (by omega) a3 h; exact ⟨w, .app k (.off trivial) k', z⟩
    · cases h
  | cons f x =>
    obtain ⟨τ', F, X, τ1, τ2, j, a1, j1, a2, j2⟩ := at_cons' a
    cases L_one (runs_does _ h) (j.back (.cons (.off trivial) (.off trivial)))
    exact ⟨_, .cons (.off trivial) (.off trivial), .pair (put a1 j1) (put a2 j2)⟩
  | split c n p =>
    obtain ⟨τ', C, N', P, τ1, τ2, j, a1, j1, a2, j2, H⟩ := at_split' a
    obtain ⟨m, l, h⟩ := j.on h
    cases m with | zero => cases h | succ m =>
    simp only [runs] at h; split at h
    · next e =>
      obtain ⟨m1, l1, e⟩ := j1.on e
      obtain ⟨g, k, z⟩ := ih m1 (by omega) a1 e; cases z
      obtain ⟨m2, l2, h⟩ := j2.on h
      obtain ⟨w, k', z⟩ := ih m2 (by omega) a2 h; exact ⟨w, .none k k', z⟩
    · next x y e =>
      obtain ⟨m1, l1, e⟩ := j1.on e
      obtain ⟨g, k, z⟩ := ih m1 (by omega) a1 e
      cases z with | pair p1 p2 =>
      obtain ⟨τ3, a3, j3⟩ := H p1 p2
      obtain ⟨m3, l3, h⟩ := j3.on h
      obtain ⟨w, k', z⟩ := ih m3 (by omega) a3 h; exact ⟨w, .some k k', z⟩
    · cases h
theorem put_shows : ∀ (d : Data) {a x}, Put a x → (Shows lazy a d ↔ Shows lazy x d) := by
  intro d
  induction d with
  | nil =>
    intro a x q
    constructor
    · intro h; cases h with | nil f => obtain ⟨w, f, z⟩ := through f x q; cases z; exact .nil f
    · intro h; cases h with | nil f =>
      cases q with | mk a b c d j =>
      obtain ⟨n, f⟩ := does_runs f; obtain ⟨m, _, f⟩ := j.on f
      obtain ⟨w, k, z⟩ := backs m (.mk a b c d) f; cases z; exact .nil (.flater k)
  | pair d e i1 i2 =>
    intro a x q
    constructor
    · intro h; cases h with | pair f s1 s2 =>
      obtain ⟨w, f, z⟩ := through f x q; cases z with | pair p1 p2 => exact .pair f ((i1 p1).1 s1) ((i2 p2).1 s2)
    · intro h; cases h with | pair f s1 s2 =>
      cases q with | mk a b c d j =>
      obtain ⟨n, f⟩ := does_runs f; obtain ⟨m, _, f⟩ := j.on f
      obtain ⟨w, k, z⟩ := backs m (.mk a b c d) f
      cases z with | pair p1 p2 => exact .pair (.flater k) ((i1 p1).2 s1) ((i2 p2).2 s2)
theorem text_shows : ∀ d : Data, Shows lazy (.later (text d) .nil) d
  | .nil => .nil (.flater .nil)
  | .pair x y => .pair (.flater (.cons (.off trivial) (.off trivial))) (text_shows x) (text_shows y)
/-- **On the lazy machine the short interpreter agrees with the machine about every closed
program**: the same answers, and an end only if there is one. -/
theorem short_agrees {p : Prog} (c : closedAt 0 p) :
    (∀ d, Gives lazy p d ↔ Gives lazy (interp p) d) ∧ (Stops lazy p ↔ Stops lazy (interp p)) := by
  obtain ⟨τ, a, j⟩ : ∃ τ, At .nil p τ ∧ Jump (.ev .nil (interp p)) (.ev τ Small.body) :=
    ⟨_, .mk (.nil (.flater .nil)) c (text_shows _) (.flater .lam),
      j_app (.app (.app .lam (.off trivial) .lam) (.off trivial) .lam)⟩
  have two : ∀ {w}, L (.ev .nil p) w → ∃ w', L (.ev .nil (interp p)) w' ∧ Ans w w' := fun h =>
    let ⟨w', k, z⟩ := through h τ a; ⟨w', j.back k, z⟩
  have fro : ∀ {w'}, L (.ev .nil (interp p)) w' → ∃ w, L (.ev .nil p) w ∧ Ans w w' := fun h =>
    let ⟨n, h⟩ := does_runs h; let ⟨m, _, h⟩ := j.on h; backs m a h
  refine ⟨fun d => ⟨?_, ?_⟩, fun ⟨w, h⟩ => (two h).imp fun _ h => h.1, fun ⟨w, h⟩ => (fro h).imp fun _ h => h.1⟩
  · rintro ⟨w, h, s⟩; obtain ⟨w', k, z⟩ := two h; refine ⟨w', k, ?_⟩
    cases z with
    | nil => exact s
    | pair p1 p2 => cases s with | nil f => cases f | pair f s1 s2 => cases f; exact .pair .fpair ((put_shows _ p1).1 s1) ((put_shows _ p2).1 s2)
    | fn => cases s with | nil f => cases f | pair f => cases f
  · rintro ⟨w', h, s⟩; obtain ⟨w, k, z⟩ := fro h; refine ⟨w, k, ?_⟩
    cases z with
    | nil => exact s
    | pair p1 p2 => cases s with | nil f => cases f | pair f s1 s2 => cases f; exact .pair .fpair ((put_shows _ p1).2 s1) ((put_shows _ p2).2 s2)
    | fn => cases s with | nil f => cases f | pair f => cases f
/-- It agrees with the eager machine too. -/
theorem short_agrees_eager {p : Prog} (c : closedAt 0 p) :
    (∀ d, Gives eager p d ↔ Gives eager (interp p) d) ∧ (Stops eager p ↔ Stops eager (interp p)) := by
  refine ⟨fun d => ((eager_agrees p).answers d).trans ((Small.self_interprets p d c).symm.trans ((eager_agrees _).answers d).symm),
    (eager_agrees p).ends.trans (Iff.trans ⟨?_, ?_⟩ (eager_agrees _).ends.symm)⟩
  · rintro ⟨v, h⟩; obtain ⟨n, r, k, _⟩ := Small.complete h .nil .nil c; exact ⟨r, interp_X.2 ⟨n, k⟩⟩
  · rintro ⟨v, h⟩; obtain ⟨n, h⟩ := interp_X.1 h; obtain ⟨r, k, _⟩ := Small.sound n p .nil _ _ .nil c h; exact ⟨r, k⟩
/-- And the two machines have different languages: one program gives nil on the one, and on the
other never ends. -/
theorem not_the_same : closedAt 0 careless ∧ Gives lazy careless .nil ∧ ¬ Stops eager careless :=
  ⟨by simp [careless, loop, turn, closedAt], old_goes_along.1, fun h => old_goes_along.2.2.2 ((eager_agrees _).ends.1 h)⟩
/-- **So the short interpreter does not settle the language**: agreeing with it about every
closed program does not make a machine's language the six forms. -/
theorem short_does_not_settle : ¬ ∀ M : Mach,
    (∀ p, closedAt 0 p → (∀ d, Gives M p d ↔ Gives M (interp p) d) ∧ (Stops M p ↔ Stops M (interp p))) →
    ∀ p, closedAt 0 p → Agrees M p p := fun h =>
  careless_never (((h lazy (fun _ c => short_agrees c) careless not_the_same.1).answers .nil).1 not_the_same.2.1)
/-- **The long one does**: the same words, and the other answer. -/
theorem long_settles : ∀ M : Mach,
    (∀ p, closedAt 0 p → (∀ d, Gives M p d ↔ Gives M (read p) d) ∧ (Stops M p ↔ Stops M (read p))) →
    ∀ p, closedAt 0 p → Agrees M p p := fun M h p c =>
  ⟨fun d => ((h p c).1 d).trans ((interp_anyhow M p).answers d), (h p c).2.trans (interp_anyhow M p).ends⟩

#print axioms short_agrees
#print axioms long_settles
#print axioms short_agrees_eager
#print axioms short_does_not_settle
end Kamea.Small.Settled
