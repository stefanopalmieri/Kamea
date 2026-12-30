import Mathlib.Logic.Equiv.Basic

/-! # The interface, first draft
Places, each with its own quales; showing; uniting. "Same" across two places
exists only through a comparator: a uniting whose result shows somewhere.
The comparator here is the FIRST version, replaced by the one in `Kamea/Interface/Comparator.lean`. -/
namespace Kamea.Interface

/-- Places, and what can show at each. Equality inside `Quale p` is the only
sameness assumed; nothing relates `Quale p` to `Quale q`. -/
structure World where
  Place : Type
  Quale : Place → Type

/-- A quale turning up at a place. -/
def World.Showing (W : World) := Σ p : W.Place, W.Quale p

/-- Uniting: what shows at several places gives something that shows at one.
The sources are a family, so one quale may show twice. -/
structure World.Uniting (W : World) where
  Slot : Type
  source : Slot → W.Place
  target : W.Place
  rule : (∀ i, W.Quale (source i)) → W.Quale target

variable {A B C : Type}

/-- Each quale of one place goes with exactly one of the other. -/
def Faithful (R : A → B → Prop) : Prop := (∀ a, ∃! b, R a b) ∧ (∀ b, ∃! a, R a b)

/-- A comparator: a two-place uniting and the quale of its target read as "same". -/
structure Comparator (A B C : Type) where
  rule : A → B → C
  same : C
  faithful : Faithful fun a b => rule a b = same

def Comparator.Match (k : Comparator A B C) (a : A) (b : B) : Prop := k.rule a b = k.same

/-! ## 1. Without a comparator -/

/-- Across two places: a relation that uses only what is given (so survives any
renaming of quales at each place separately) holds of all pairs or of none. -/
theorem nothing_across (R : A → B → Prop)
    (h : ∀ (f : A ≃ A) (g : B ≃ B) a b, R (f a) (g b) ↔ R a b) (a a' : A) (b b' : B) :
    R a b ↔ R a' b' := by
  classical
  simpa using (h (Equiv.swap a a') (Equiv.swap b b') a b).symm

/-- Within one place, such a relation can see same/different, and nothing else. -/
theorem same_different_within (R : A → A → Prop)
    (h : ∀ (f : A ≃ A) a b, R (f a) (f b) ↔ R a b) :
    (∀ a a', R a a ↔ R a' a') ∧
    (∀ a b a' b', a ≠ b → a' ≠ b' → (R a b ↔ R a' b')) := by
  classical
  refine ⟨fun a a' => by simpa using (h (Equiv.swap a a') a a).symm, ?_⟩
  intro a b a' b' n n'
  have hb : a' ≠ Equiv.swap a a' b := fun e =>
    n ((Equiv.swap a a').injective ((Equiv.swap_apply_left a a').trans e))
  have := h ((Equiv.swap a a').trans (Equiv.swap (Equiv.swap a a' b) b')) a b
  simpa [Equiv.swap_apply_of_ne_of_ne hb n'] using this.symm

/-! ## 2. Comparators need not agree -/

noncomputable def ofPairing (e : A ≃ B) : Comparator A B Prop where
  rule a b := e a = b
  same := True
  faithful := by
    simp only [eq_iff_iff, iff_true]
    exact ⟨fun a => ⟨e a, rfl, fun _ h => h.symm⟩,
      fun b => ⟨e.symm b, by simp, fun a h => by simp [← h]⟩⟩

/-- Inverted spectrum: whatever one comparator matches, another equally good one denies. -/
theorem another_disagrees (e : A ≃ B) {a a' : A} (n : a ≠ a') :
    ∃ e' : A ≃ B, (ofPairing e).Match a (e a) ∧ ¬ (ofPairing e').Match a (e a) := by
  classical
  refine ⟨(Equiv.swap a a').trans e, by simp [Comparator.Match, ofPairing], ?_⟩
  simpa [Comparator.Match, ofPairing] using fun h => n h.symm

/-- Three places, a comparator for each pair, and "same as, same as" fails round the circle. -/
theorem circle : ∃ (ab bc ac : Bool ≃ Bool), ∀ x y z,
    (ofPairing ab).Match x y → (ofPairing bc).Match y z → ¬ (ofPairing ac).Match x z := by
  refine ⟨Equiv.refl _, Equiv.refl _, ⟨not, not, Bool.not_not, Bool.not_not⟩, ?_⟩
  intro x y z h1 h2
  simp only [Comparator.Match, ofPairing, eq_iff_iff, iff_true, Equiv.refl_apply] at *
  subst h1; subst h2; cases x <;> simp

/-! ## 3. What a comparator does not carry -/

/-- Its "same" is one quale for every matching pair: it tells that they match, not what they are. -/
theorem same_forgets (k : Comparator A B C) (a a' : A) :
    ∃ b b', k.Match a b ∧ k.Match a' b' ∧ k.rule a b = k.rule a' b' := by
  obtain ⟨b, hb, -⟩ := k.faithful.1 a
  obtain ⟨b', hb', -⟩ := k.faithful.1 a'
  exact ⟨b, b', hb, hb', hb.trans hb'.symm⟩

/-- With two quales a side, "different" is as good a matching as "same". -/
theorem two_cannot_tell (R : Bool → Bool → Prop) (h : Faithful R) :
    Faithful fun a b => ¬ R a b := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro a
    obtain ⟨b, hb, u⟩ := h1 a
    refine ⟨!b, fun h => by simpa using u _ h, fun c hc => ?_⟩
    cases b <;> cases c <;> simp_all
  · intro b
    obtain ⟨a, ha, u⟩ := h2 b
    refine ⟨!a, fun h => by simpa using u _ h, fun c hc => ?_⟩
    cases a <;> cases c <;> simp_all

/-- With three or more, it is not: which one is "same" can be told from the pattern. -/
theorem three_can_tell (R : A → B → Prop) (h : Faithful R) {x y z : A}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : ¬ Faithful fun a b => ¬ R a b := by
  rintro ⟨-, h'⟩
  obtain ⟨b, hb, -⟩ := h.1 x
  obtain ⟨_, _, u⟩ := h.2 b
  obtain ⟨_, _, u'⟩ := h' b
  have ny : ¬ R y b := fun r => xy ((u _ hb).trans (u _ r).symm)
  have nz : ¬ R z b := fun r => xz ((u _ hb).trans (u _ r).symm)
  exact yz ((u' _ ny).trans (u' _ nz).symm)

/-! ## 4. Turning toward itself -/

/-- If the quales of one place stand for rules on that place, some rule has no quale. -/
theorem some_rule_unnamed (u : A → A → B) {b b' : B} (n : b ≠ b') :
    ∃ f : A → B, ∀ a, u a ≠ f := by
  classical
  refine ⟨fun a => if u a a = b then b' else b, fun a h => ?_⟩
  have := congrFun h a
  by_cases e : u a a = b
  · simp [e] at this; exact n this
  · simp [e] at this

#print axioms nothing_across
#print axioms same_different_within
#print axioms another_disagrees
#print axioms circle
#print axioms same_forgets
#print axioms two_cannot_tell
#print axioms three_can_tell
#print axioms some_rule_unnamed
end Kamea.Interface
