import Kamea.Features.Basic
import Kamea.Trees
import Mathlib.Data.Nat.Pairing

/-!
# Two languages, each without one of the features

Tree calculus opens every function, and there a program writes every value down. Endlessly many
trees at once have no finite list of beginnings, and no program there reads every value.
-/

namespace Kamea.Features

section TreesI
open Kamea.Trees Tree
/-- **Tree calculus**: all but `Opaque`. Every value is data. -/
def trees : Lang where
  V := Tree
  App := Ap
  one := Ap.one
  k := stem leaf
  s := fork (stem (fork leaf leaf)) leaf
  k_is x := ⟨fork leaf x, .stem, fun y r => ⟨fun h => by cases h; rfl, fun h => h ▸ .keep⟩⟩
  s_is f := ⟨stem (stem f), .share .keep .leaf .leaf, fun g => ⟨fork (stem f) g, .stem, fun x r =>
    ⟨fun h => by cases h with | share a b c => exact ⟨_, _, a, b, c⟩, fun ⟨_, _, a, b, c⟩ => .share a b c⟩⟩⟩
  D := Tree
  dat := id
  dat_inj := id
  nil := leaf
  pair := fork
  nil_ne := by simp
  join := ⟨leaf, fun x y => ⟨stem x, .leaf, .stem⟩⟩
  split a g := ⟨fork (fork a leaf) g, .onLeaf, fun x y r ⟨h, h1, h2⟩ => .onFork h1 h2⟩
theorem trees_alike {a b : Tree} : trees.Alike a b ↔ a = b :=
  ⟨fun h => only_itself.1 h, fun h => h ▸ .refl _⟩
theorem trees_finite : trees.Finite := ⟨[], fun v => ⟨v, .dat (L := trees) v, .refl _⟩⟩
/-- **There a program does write values down**, in a most general way that programs read. -/
theorem trees_write : ∃ W, trees.MostGeneral W ∧ ∃ q, ∀ v, ∃ t, trees.App q v (trees.dat t) ∧ W t v := by
  refine ⟨Lang.Text [], Lang.most_general (l := []) (fun v => ⟨v, .dat (L := trees) v, .refl _⟩), ?_⟩
  obtain ⟨g, h⟩ := Lang.data_written (L := trees) []
  exact ⟨g, fun v => ⟨_, h v⟩⟩
def eqt : Tree → Tree
  | leaf => fork (fork leaf (fork leaf (stem leaf))) (fork leaf (fork leaf (stem leaf)))
  | stem a => fork (fork (stem leaf) (eqt a)) (fork leaf (fork leaf (stem leaf)))
  | fork a b => fork (fork (stem leaf) (fork leaf (stem leaf)))
      (fork (stem (fork leaf (fork (fork (eqt b) (fork leaf (fork leaf (stem leaf)))) leaf))) (eqt a))
/-- One program for each tree, which says of any whether it is that one. -/
theorem eqt_is : ∀ t u, Ap (eqt t) u (if u = t then leaf else stem leaf)
  | leaf, leaf => .onLeaf
  | leaf, stem _ => .onStem .keep
  | leaf, fork _ _ => .onFork .keep .keep
  | stem _, leaf => .onLeaf
  | stem a, stem u => by simpa using Ap.onStem (eqt_is a u)
  | stem _, fork _ _ => .onFork .keep .keep
  | fork _ _, leaf => .onLeaf
  | fork _ _, stem _ => .onStem .keep
  | fork a b, fork u v => by
    have h := eqt_is a u
    by_cases e : u = a
    · rw [if_pos e] at h
      have := Ap.onFork (w := stem leaf) (x := fork leaf (stem leaf)) (.share .keep h (.onLeaf (x := fork leaf (fork leaf (stem leaf))) (y := leaf))) (eqt_is b v)
      simpa [eqt, e] using this
    · rw [if_neg e] at h
      have := Ap.onFork (w := stem leaf) (x := fork leaf (stem leaf)) (v := v) (.share .keep h (.onStem (w := eqt b) (x := fork leaf (fork leaf (stem leaf))) (y := leaf) .keep)) .keep
      simpa [eqt, e] using this
def twice : Tree := fork (stem (fork (stem (stem leaf)) (stem leaf))) (fork (stem (stem leaf)) (stem leaf))
theorem twice_never {r} : ¬ Ap twice twice r := by
  have i : ∀ {z w}, Ap (fork (stem (stem leaf)) (stem leaf)) z w → w = z := by
    intro z w h; cases h with | share a b c => cases a; cases b; cases c; rfl
  have key : ∀ {f z r}, Ap f z r → f = twice → z = twice → False := by
    intro f z r h
    induction h with
    | share a b c _ _ ic =>
      intro e e'; injection e with e1 e2; injection e1 with e1; subst e1; subst e2
      exact ic ((i a).trans e') ((i b).trans e')
    | _ => intro e; simp [twice] at e
  exact fun h => key h rfl rfl
/-- Answers on `leaf`, and not on `stem leaf`. -/
def onlyLeaf : Tree := fork (fork leaf (fork (stem (fork leaf twice)) (fork leaf twice))) leaf
theorem trees_recognise : trees.Recognises := fun t => by
  refine ⟨fork (stem (fork leaf onlyLeaf)) (eqt t), ⟨leaf, ?_⟩, fun u ne r h => ?_⟩
  · have := eqt_is t t; rw [if_pos rfl] at this; exact .share .keep this .onLeaf
  · have q := eqt_is t u; rw [if_neg ne] at q
    cases h with | share a b c =>
    cases a; cases Ap.one b q
    unfold onlyLeaf at c
    cases c with | onStem c => cases c with | share a b c => cases a; cases b; exact twice_never c
/-- So what is missing there is `Opaque`. -/
theorem trees_not_opaque : ¬ trees.Opaque := fun o => by
  obtain ⟨W, m, q⟩ := trees_write; exact Lang.no_writing o trees_recognise m.1 q

/-- **Endlessly many trees at once**, called each on its own: a language that is not `Finite`.
(Nor is it shown to be `Opaque`.) -/
def many : Lang where
  V := Nat → Tree
  App f x r := ∀ i, Ap (f i) (x i) (r i)
  one h k := funext fun i => (h i).one (k i)
  k _ := trees.k
  s _ := trees.s
  k_is x := ⟨fun i => fork leaf (x i), fun _ => .stem, fun y r =>
    ⟨fun h => funext fun i => by have := h i; generalize r i = z at *; cases this; rfl, fun h _ => h ▸ .keep⟩⟩
  s_is f := ⟨fun i => stem (stem (f i)), fun _ => .share .keep .leaf .leaf, fun g => ⟨fun i => fork (stem (f i)) (g i), fun _ => .stem,
    fun x r => ⟨fun h => by
      have : ∀ i, ∃ a b, Ap (f i) (x i) a ∧ Ap (g i) (x i) b ∧ Ap a b (r i) := fun i => by
        have := h i; cases this with | share a b c => exact ⟨_, _, a, b, c⟩
      choose a b h using this
      exact ⟨a, b, fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2⟩,
      fun ⟨_, _, a, b, c⟩ i => .share (a i) (b i) (c i)⟩⟩⟩
  D := Tree
  dat t _ := t
  dat_inj h := congrFun h 0
  nil := leaf
  pair := fork
  nil_ne := by simp
  join := ⟨fun _ => leaf, fun x y => ⟨fun _ => stem x, fun _ => .leaf, fun _ => .stem⟩⟩
  split a g := ⟨fun i => fork (fork (a i) leaf) (g i), fun _ => .onLeaf, fun x y r ⟨h, h1, h2⟩ i => .onFork (h1 i) (h2 i)⟩
theorem many_alike {f g : Nat → Tree} (h : many.Alike f g) : f = g := by
  funext i
  by_cases e : f i = g i
  · exact e
  obtain ⟨c, h1, h2⟩ := told_apart e leaf (stem leaf)
  have := (h (fun j => if j = i then c else fork leaf leaf) leaf).1 (fun j => by
    by_cases q : j = i
    · subst q; simpa using h1
    · simpa [q] using Ap.keep)
  have := this i
  simp only [if_true] at this
  cases this.one h2
def code : Tree → Nat | leaf => 0 | stem a => 2 * code a + 1 | fork a b => 2 * Nat.pair (code a) (code b) + 2
theorem code_inj : ∀ {a b}, code a = code b → a = b := by
  intro a
  induction a with
  | leaf => intro b h; cases b <;> simp [code] at h; rfl
  | stem a i => intro b h; cases b with
    | leaf => simp [code] at h
    | stem b => have : code a = code b := by simp only [code] at h; omega
                rw [i this]
    | fork => simp only [code] at h; omega
  | fork a a' i j => intro b h; cases b with
    | leaf => simp [code] at h
    | stem => simp only [code] at h; omega
    | fork b b' =>
      have h : Nat.pair (code a) (code a') = Nat.pair (code b) (code b') := by simp only [code] at h; omega
      obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h; rw [i h1, j h2]
/-- **There nothing covers the values and can be read**: they are more than the texts. -/
theorem many_not_finite : ¬ many.Finite := by
  intro h
  obtain ⟨W, ⟨q, hq⟩, cov⟩ := Lang.self_reading.1.2 h
  -- `v` differs, at the place `code t`, from what is read from `t`
  classical
  have ex : ∀ n, ∃ x : Tree, ∀ t r, code t = n → many.App q (many.dat t) r → x = stem (r n) := fun n => by
    by_cases h : ∃ t r, code t = n ∧ many.App q (many.dat t) r
    · obtain ⟨t, r, c, a⟩ := h
      refine ⟨stem (r n), fun t' r' c' a' => ?_⟩
      cases code_inj (c.trans c'.symm); rw [many.one a a']
    · exact ⟨leaf, fun t r c a => absurd ⟨t, r, c, a⟩ h⟩
  choose v hv using ex
  obtain ⟨t, w⟩ := cov v
  obtain ⟨r, a, z⟩ := hq t v w
  have e := congrFun (many_alike z) (code t)
  rw [hv _ t r rfl a] at e
  exact absurd (congrArg sizeOf e) (by simp)
end TreesI

/-- Tree calculus has two of the three. -/
theorem trees_has : trees.Finite ∧ ¬ trees.Opaque ∧ trees.Recognises := ⟨trees_finite, trees_not_opaque, trees_recognise⟩

#print axioms trees_has
#print axioms trees_write
#print axioms many_not_finite

end Kamea.Features
