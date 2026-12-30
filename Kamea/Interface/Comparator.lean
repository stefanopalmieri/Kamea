import Mathlib.Logic.Equiv.Basic

/-! # Comparator, second draft
A comparator brings what shows at several places into ONE place. "Same" is then the
sameness already given inside that place: no quale has to mean "same". -/
namespace Kamea.Comparator

structure Comparator {I : Type} (Q : I → Type) where
  At : Type
  into : ∀ i, Q i → At

variable {I : Type} {Q : I → Type}

def Comparator.Match (k : Comparator Q) {i j : I} (a : Q i) (b : Q j) : Prop :=
  k.into i a = k.into j b

/-- One comparator: no circle, whatever it blurs. -/
theorem no_circle (k : Comparator Q) {i j l : I} {a : Q i} {b : Q j} {c : Q l}
    (h : k.Match a b) (h' : k.Match b c) : k.Match a c := h.trans h'

/-- Separate pairwise matchings of three places come from one comparator
exactly when they already agree round the circle. -/
theorem one_comparator_iff {A B C : Type} (ab : A ≃ B) (bc : B ≃ C) (ac : A ≃ C) :
    (∃ (D : Type) (f : A → D) (g : B → D) (h : C → D),
      (∀ a b, ab a = b ↔ f a = g b) ∧ (∀ b c, bc b = c ↔ g b = h c) ∧
      (∀ a c, ac a = c ↔ f a = h c)) ↔ ∀ a, bc (ab a) = ac a := by
  constructor
  · rintro ⟨D, f, g, h, h1, h2, h3⟩ a
    exact ((h3 a _).2 (((h1 a _).1 rfl).trans ((h2 _ _).1 rfl))).symm
  · intro e
    refine ⟨C, ac, bc, id, fun a b => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    rw [← e a]; exact bc.injective.eq_iff.symm

/-- Different systems may still match differently (inverted spectrum). -/
theorem another_disagrees {A B : Type} (e : A ≃ B) {a a' : A} (n : a ≠ a') :
    ∃ e' : A ≃ B, e' a ≠ e a := by
  classical
  exact ⟨(Equiv.swap a a').trans e, by simpa using n.symm⟩

#print axioms no_circle
#print axioms one_comparator_iff
#print axioms another_disagrees
end Kamea.Comparator
