/-! # Tree calculus, for comparison
Barry Jay's tree calculus (*Reflective Programs in Tree Calculus*, 2021) has one node and five
rules, given here as on treecalcul.us. Every value is a program and every program can be opened.

* `told_apart`: **whatever two different programs there are, a program tells them apart**, even
  if they give the same on every input (`same_but_told_apart`).
* `only_itself`: so nothing can be put for a program but itself.

The first is Jay's (his Theorems 11 and 12, for one program that compares any two); here each two
have their own. Wand (1998) found the like for a Lisp whose functions can see their arguments
unevaluated. `Kamea/Lisp/Equals.lean` has the contrast, for our Lisp. -/
namespace Kamea.Trees
inductive Tree | leaf | stem (a : Tree) | fork (a b : Tree)
  deriving DecidableEq
open Tree
/-- `Ap f z r`: the program `f`, given `z`, comes to `r`. -/
inductive Ap : Tree → Tree → Tree → Prop
  | leaf {z} : Ap leaf z (stem z)
  | stem {y z} : Ap (stem y) z (fork y z)
  | keep {y z} : Ap (fork leaf y) z y
  | share {x y z f g r} : Ap x z f → Ap y z g → Ap f g r → Ap (fork (stem x) y) z r
  | onLeaf {w x y} : Ap (fork (fork w x) y) leaf w
  | onStem {w x y u r} : Ap x u r → Ap (fork (fork w x) y) (stem u) r
  | onFork {w x y u v f r} : Ap y u f → Ap f v r → Ap (fork (fork w x) y) (fork u v) r
/-- A program has one result at most. -/
theorem Ap.one {f z r s : Tree} (h : Ap f z r) (k : Ap f z s) : r = s := by
  induction h generalizing s with
  | leaf => cases k; rfl
  | stem => cases k; rfl
  | keep => cases k; rfl
  | share _ _ _ i1 i2 i3 => cases k with | share a b c => cases i1 a; cases i2 b; exact i3 c
  | onLeaf => cases k; rfl
  | onStem _ i => cases k with | onStem a => exact i a
  | onFork _ _ i1 i2 => cases k with | onFork a b => cases i1 a; exact i2 b

/-- **Any two different programs are told apart by a program**, with whatever answers you like. -/
theorem told_apart : ∀ {a b : Tree}, a ≠ b → ∀ p q, ∃ c, Ap c a p ∧ Ap c b q
  | leaf, leaf, h, _, _ => absurd rfl h
  | leaf, stem _, _, p, q => ⟨fork (fork p (fork leaf q)) leaf, .onLeaf, .onStem .keep⟩
  | leaf, fork _ _, _, p, q => ⟨fork (fork p leaf) (fork leaf (fork leaf q)), .onLeaf, .onFork .keep .keep⟩
  | stem _, leaf, _, p, q => ⟨fork (fork q (fork leaf p)) leaf, .onStem .keep, .onLeaf⟩
  | stem _, fork _ _, _, p, q => ⟨fork (fork leaf (fork leaf p)) (fork leaf (fork leaf q)), .onStem .keep, .onFork .keep .keep⟩
  | fork _ _, leaf, _, p, q => ⟨fork (fork q leaf) (fork leaf (fork leaf p)), .onFork .keep .keep, .onLeaf⟩
  | fork _ _, stem _, _, p, q => ⟨fork (fork leaf (fork leaf q)) (fork leaf (fork leaf p)), .onFork .keep .keep, .onStem .keep⟩
  | stem a, stem b, h, p, q =>
    let ⟨c, h1, h2⟩ := told_apart (a := a) (b := b) (fun e => h (by rw [e])) p q
    ⟨fork (fork leaf c) leaf, .onStem h1, .onStem h2⟩
  | fork a a', fork b b', h, p, q =>
    if e : a = b then
      let ⟨c, h1, h2⟩ := told_apart (a := a') (b := b') (fun e' => h (by rw [e, e'])) p q
      ⟨fork (fork leaf leaf) (fork leaf c), .onFork .keep h1, .onFork .keep h2⟩
    else
      let ⟨c, h1, h2⟩ := told_apart e (fork leaf p) (fork leaf q)
      ⟨fork (fork leaf leaf) c, .onFork h1 .keep, .onFork h2 .keep⟩
/-- **Nothing can be put for a program but itself.** -/
theorem only_itself {a b : Tree} : (∀ c r, Ap c a r ↔ Ap c b r) ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_cases e : a = b
  · exact e
  · obtain ⟨c, h1, h2⟩ := told_apart e leaf (stem leaf)
    cases ((h c leaf).1 h1).one h2
/-- Two programs that give the same on every input, and are told apart. -/
theorem same_but_told_apart : ∃ f g : Tree, (∀ z r, Ap f z r ↔ Ap g z r) ∧
    ∃ c, Ap c f leaf ∧ Ap c g (stem leaf) := by
  refine ⟨fork leaf leaf, fork (stem (fork leaf (fork leaf leaf))) leaf, fun z r => ⟨fun h => ?_, fun h => ?_⟩,
    told_apart (by simp) _ _⟩
  · cases h; exact .share .keep .leaf .keep
  · cases h with | share a b c => cases a; cases b; cases c; exact .keep

#print axioms told_apart
#print axioms only_itself
#print axioms same_but_told_apart
end Kamea.Trees
