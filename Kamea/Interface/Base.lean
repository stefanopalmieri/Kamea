import Kamea.Interface.Forced
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Basic

/-! # The base
Plain statement: `Kamea/README.md`.

Assumed of any system:
1. SHOWING. A quale at a place, neither without the other (`Showing`). Within a place,
   quales are the same or different, and that is all.
2. UNITING. Things are put into places of something new (`Thing.unite`), which can itself
   be put into places.
Added only for systems that describe themselves:
3. AGAIN. A system can use its own rule on a result (`Rule.again`).

Lean unites two at a time; more can be had by uniting again. -/
namespace Kamea.Interface.Base

/-! ## 1. Showing -/

/-- Places, each with its own quales. A quale cannot be mentioned without its place. -/
structure World where
  Place : Type
  Quale : Place → Type
  /-- Within a place: same or different. -/
  same : ∀ p, DecidableEq (Quale p)

/-- What is given: a quale at a place. -/
structure World.Showing (W : World) where
  place : W.Place
  quale : W.Quale place

/-- Nothing given relates the quales of two places: a relation that survives renaming the
quales of each place separately holds always or never. -/
theorem nothing_across {W : World} {p q : W.Place} (R : W.Quale p → W.Quale q → Prop)
    (h : ∀ (f : W.Quale p ≃ W.Quale p) (g : W.Quale q ≃ W.Quale q) a b, R (f a) (g b) ↔ R a b)
    (a a' : W.Quale p) (b b' : W.Quale q) : R a b ↔ R a' b' := by
  haveI := W.same p; haveI := W.same q
  simpa using (h (Equiv.swap a a') (Equiv.swap b b') a b).symm

/-! ## 2. Uniting -/

/-- What can be had at one place whose quales are `Q`: a quale showing there, or two things
put into the two places of something new. -/
inductive Thing (Q : Type) where
  | shows : Q → Thing Q
  | unite : Thing Q → Thing Q → Thing Q
open Thing

/-- With several places in play, what is united are showings, each with its place. -/
abbrev World.Built (W : World) := Thing W.Showing

variable {Q : Type}

/-- One quale in two places is not one quale. -/
theorem two_not_one (a : Thing Q) : unite a a ≠ a := by
  intro h
  induction a with
  | shows q => cases h
  | unite a b ih _ => injection h with h1 h2; rw [← h1.symm.trans h2] at h1; exact ih h1

/-- Uniting is not already contained in showing: with finitely many quales, two or more,
no way of answering two quales with one keeps both. -/
theorem uniting_needed [Finite Q] {a b : Q} (n : a ≠ b) (f : Q × Q → Q) :
    ¬ Function.Injective f := by
  classical
  intro h
  haveI := Fintype.ofFinite Q
  have h1 := Fintype.card_le_of_injective f h
  have h2 : 1 < Fintype.card Q := Fintype.one_lt_card_iff.2 ⟨a, b, n⟩
  rw [Fintype.card_prod] at h1
  exact absurd (Nat.mul_lt_mul_of_pos_left h2 (by omega : 0 < Fintype.card Q)) (by omega)

/-! ## 3. A system that describes itself
At one place, among whose quales are seven used as marks. `e` says which: every quale is a
mark or one of the others. The rules are those of `Kamea/Interface/SelfDescription.lean`. -/
open SelfDescription (Mark Built Rule System)

section
variable {X : Type} (e : Q ≃ Mark ⊕ X)

def toBuilt : Thing Q → Built X
  | .shows q => .quale (e q)
  | .unite a b => .two (toBuilt a) (toBuilt b)
def ofBuilt : Built X → Thing Q
  | .quale q => .shows (e.symm q)
  | .two a b => .unite (ofBuilt a) (ofBuilt b)
@[simp] theorem to_of : ∀ b : Built X, toBuilt e (ofBuilt e b) = b
  | .quale q => by simp [toBuilt, ofBuilt]
  | .two a b => by simp [toBuilt, ofBuilt, to_of a, to_of b]
@[simp] theorem of_to : ∀ t : Thing Q, ofBuilt e (toBuilt e t) = t
  | .shows q => by simp [toBuilt, ofBuilt]
  | .unite a b => by simp [toBuilt, ofBuilt, of_to a, of_to b]

variable [DecidableEq X]

/-- The system with rule `p`: when `x` shows, `v` comes of it. -/
def Does (p : Rule X) (x v : Thing Q) : Prop := System p (toBuilt e x) (toBuilt e v)

/-- The description of a rule, as a thing of the same kind as any other. -/
def describe (p : Rule X) : Thing Q := ofBuilt e (SelfDescription.describe p)
/-- What the reader is shown: the description, where to start in it, and `x`. -/
def shown (d x : Thing Q) : Thing Q := unite d (unite d x)
def reader : Rule X := SelfDescription.reader

/-- One system reads every description at its place. -/
theorem reads (p : Rule X) (x v : Thing Q) :
    Does e reader (shown (describe e p) x) v ↔ Does e p x v := by
  have := SelfDescription.read_back p (toBuilt e x) (toBuilt e v)
  simpa [Does, shown, describe, reader, toBuilt, SelfDescription.StandsFor,
    SelfDescription.shown] using this

/-- Its own included. -/
theorem reads_itself (x v : Thing Q) :
    Does e reader (shown (describe e (reader : Rule X)) x) v ↔ Does e reader x v := reads e _ x v

/-- **`again` is needed for this.** Whatever way descriptions are written at this place, a
system that reads them all uses its own rule again. -/
theorem again_needed {E : Rule X} (δ : Rule X → Thing Q)
    (h : ∀ p x v, Does e E (unite (δ p) x) v ↔ Does e p x v) :
    SelfDescription.uses .again E = true :=
  SelfDescription.again_forced (δ := fun p => toBuilt e (δ p)) fun p x v => by
    simpa [Does, toBuilt] using h p (ofBuilt e x) (ofBuilt e v)

/-- **What shows does not settle how it is taken.** One rule, the same dots, and a different
result according to what else is held. -/
theorem held_matters (dots : Thing Q) : ∃ (p : Rule X) (held held' v v' : Thing Q),
    Does e p (unite held dots) v ∧ Does e p (unite held' dots) v' ∧ v ≠ v' := by
  let m (k : Mark) : Thing Q := .shows (e.symm (.inl k))
  let p : Rule X := .same (.left .whole) (.keep (SelfDescription.mark .whole))
    (.unite (.right .whole) (.right .whole)) (.right .whole)
  refine ⟨p, m .whole, m .keep, unite dots dots, dots, ?_, ?_, two_not_one dots⟩
  · refine SelfDescription.r_same (SelfDescription.r_left SelfDescription.r_whole)
      SelfDescription.r_keep ?_
    simpa [m, toBuilt, SelfDescription.sameQuale, SelfDescription.mark] using
      SelfDescription.r_unite (SelfDescription.r_right SelfDescription.r_whole)
        (SelfDescription.r_right SelfDescription.r_whole)
  · refine SelfDescription.r_same (SelfDescription.r_left SelfDescription.r_whole)
      SelfDescription.r_keep ?_
    simpa [m, toBuilt, SelfDescription.sameQuale, SelfDescription.mark] using
      SelfDescription.r_right SelfDescription.r_whole
end

#print axioms nothing_across
#print axioms two_not_one
#print axioms uniting_needed
#print axioms reads
#print axioms reads_itself
#print axioms again_needed
#print axioms held_matters
end Kamea.Interface.Base
