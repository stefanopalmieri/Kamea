import Kamea.Interface.Base

/-! # What cannot be opened from here
A `View` is what can be done from some place with things of a kind, and what comes of it.
Two things are `Alike` from there when nothing that can be done there tells them apart.

This is the old idea of telling things apart only by what can be observed (Leibniz; in
programming, Morris 1968). What is asked here is what it makes of the assumptions in
`Kamea/Interface/Base.lean`, and which systems come out differently:

* `hidden_iff`: what a view hides is exactly what cannot be had from what shows there.
* `face_open`, `face_gives`, `face_least`: things that were built show from there as the quales
  of one place, with nothing further hidden behind them.
* `heater_closed`, `sensor_open`: three samples and their average.
* `system_open`: the self-describing system hides nothing from its own rules.

The languages are in `Kamea/Closed.lean`. -/
namespace Kamea.Here

/-- What can be done from a place, to things of kind `T`, and what comes of it. -/
structure View (T : Type) where
  Do : Type
  Out : Type
  gives : Do → T → Out → Prop

variable {T P S : Type}
namespace View
/-- Nothing that can be done from here tells them apart. -/
def Alike (V : View T) (a b : T) : Prop := ∀ d o, V.gives d a o ↔ V.gives d b o
/-- From here, different things are always told apart. -/
def Open (V : View T) : Prop := ∀ a b, V.Alike a b → a = b
/-- `part` is something about how the thing is made. It is hidden from here if two things
alike from here differ in it. -/
def Hides (V : View T) (part : T → P) : Prop := ∃ a b, V.Alike a b ∧ part a ≠ part b

theorem open_iff (V : View T) : V.Open ↔ ∀ (P : Type) (part : T → P), ¬ V.Hides part := by
  constructor
  · rintro h P part ⟨a, b, k, n⟩; exact n (by rw [h a b k])
  · intro h a b k; by_contra n; exact h T id ⟨a, b, k, n⟩

/-! ## What shows from here -/
def setoid (V : View T) : Setoid T where
  r := V.Alike
  iseqv := ⟨fun _ _ _ => .rfl, fun h d o => (h d o).symm, fun h k d o => (h d o).trans (k d o)⟩
/-- What a thing is from here, and no more. -/
def Face (V : View T) : Type := Quotient V.setoid
def face (V : View T) (t : T) : V.Face := Quotient.mk V.setoid t
theorem face_eq {V : View T} {a b : T} : V.face a = V.face b ↔ V.Alike a b :=
  ⟨fun h => Quotient.exact (s := V.setoid) h, fun h => Quotient.sound (s := V.setoid) h⟩

/-- **Hidden means: not to be had from what shows.** -/
theorem hidden_iff (V : View T) (part : T → P) :
    V.Hides part ↔ ¬ ∃ f : V.Face → P, ∀ t, f (V.face t) = part t := by
  constructor
  · rintro ⟨a, b, k, n⟩ ⟨f, hf⟩; exact n (by rw [← hf a, ← hf b, face_eq.2 k])
  · intro h; by_contra n
    refine h ⟨Quotient.lift (s := V.setoid) part fun a b k => ?_, fun _ => rfl⟩
    by_contra m; exact n ⟨a, b, k, m⟩

/-- The same doings, on what shows. -/
def onFace (V : View T) : View V.Face where
  Do := V.Do
  Out := V.Out
  gives d := Quotient.lift (s := V.setoid) (fun t o => V.gives d t o) fun _ _ h => funext fun o => propext (h d o)
/-- Nothing is lost from here by having only what shows ... -/
theorem face_gives (V : View T) (d : V.Do) (t : T) (o : V.Out) : V.onFace.gives d (V.face t) o ↔ V.gives d t o := .rfl
/-- ... and nothing more is hidden behind it. -/
theorem face_open (V : View T) : V.onFace.Open := by
  intro a b
  induction a using Quotient.ind; induction b using Quotient.ind
  exact fun h => Quotient.sound (s := V.setoid) h
/-- Whatever else would serve from here in place of the things gives what shows, in one way. -/
theorem face_least (V : View T) (s : T → S) (hs : Function.Surjective s)
    (h : ∀ a b, s a = s b → V.Alike a b) : ∃! f : S → V.Face, ∀ t, f (s t) = V.face t := by
  choose g hg using hs
  refine ⟨fun x => V.face (g x), fun t => face_eq.2 (h _ _ (hg _)), fun f hf => funext fun x => ?_⟩
  have := hf (g x); rwa [hg] at this

/-- **Something built becomes something given.** A place in the sense of the base, whose
quales are what shows from here. The sameness is ours: whether it can be asked from here is a
further question, answered yes by `heater_compares` and no by `Closed.no_comparing`. -/
noncomputable def place (V : View T) : Interface.Base.World where
  Place := Unit
  Quale _ := V.Face
  same _ := Classical.decEq _
end View

/-! ## The thermostat -/
/-- Any question at all, but only about what `m` makes of the thing. -/
def after (m : T → S) : View T := ⟨S → Bool, Bool, fun q t o => q (m t) = o⟩
theorem after_alike (m : T → S) (a b : T) : (after m).Alike a b ↔ m a = m b := by
  classical
  constructor
  · intro h
    have k : decide (m b = m a) = true := (h (fun s => decide (s = m a)) true).1 (decide_eq_true rfl)
    exact (of_decide_eq_true k).symm
  · intro h q o; show q (m a) = o ↔ q (m b) = o; rw [h]
/-- What is hidden stays hidden from everything further on. -/
theorem further_on {U : Type} (m : T → S) (k : S → U) {a b : T} (h : (after m).Alike a b) :
    (after (k ∘ m)).Alike a b := by
  rw [after_alike] at *; simp [h]

abbrev Samples := Nat × Nat × Nat
def average (s : Samples) : Nat := (s.1 + s.2.1 + s.2.2) / 3
/-- The heater has the average, the sensor has the samples. -/
def heater : View Samples := after average
def sensor : View Samples := after id
theorem heater_closed : heater.Hides (P := Samples) id :=
  ⟨(19, 20, 21), (20, 20, 20), (after_alike _ _ _).2 (by decide), by decide⟩
theorem sensor_open : sensor.Open := fun _ _ h => (after_alike _ _ _).1 h
/-- From the heater, whether two readings are the same can be asked. -/
theorem heater_compares : ∃ q : Nat → Nat → Bool, ∀ s t, q (average s) (average t) = true ↔ heater.Alike s t :=
  ⟨fun a b => decide (a = b), fun s t => by rw [heater, after_alike]; simp⟩

/-! ## The self-describing system -/
open SelfDescription
variable {X : Type} [DecidableEq X]
/-- From inside: everything a rule can do. -/
def system (X : Type) [DecidableEq X] : View (Built X) := ⟨Rule X, Built X, fun p x v => System p x v⟩
theorem parted : ∀ (a b : Built X), a ≠ b → ∀ (A B : Built X) (s : Rule X),
    (∀ p, Runs p s A a) → (∀ p, Runs p s B b) → ∀ u v, ∃ e, ∀ p, Runs p e A u ∧ Runs p e B v
  | .quale q, b, n, A, B, s, ha, hb, u, v =>
    ⟨.same s (.keep (.quale q)) (.keep u) (.keep v), fun p =>
      ⟨r_same (ha p) r_keep (by simpa [sameQuale] using r_keep), r_same (hb p) r_keep (by
        have : sameQuale b (.quale q) = false := by
          cases b with
          | quale r => simpa [sameQuale] using fun h : r = q => n (by rw [h])
          | two => rfl
        simpa [this] using r_keep)⟩⟩
  | .two a a', .quale q, _, A, B, s, ha, hb, u, v =>
    ⟨.same s (.keep (.quale q)) (.keep v) (.keep u), fun p =>
      ⟨r_same (ha p) r_keep (by simpa [sameQuale] using r_keep),
       r_same (hb p) r_keep (by simpa [sameQuale] using r_keep)⟩⟩
  | .two a a', .two b b', n, A, B, s, ha, hb, u, v => by
    by_cases h : a = b
    · exact parted a' b' (fun h' => n (by rw [h, h'])) A B (.right s) (fun p => r_right (ha p)) (fun p => r_right (hb p)) u v
    · exact parted a b h A B (.left s) (fun p => r_left (ha p)) (fun p => r_left (hb p)) u v
/-- **On the base alone nothing built is closed.** In a system with the seven abilities, any
two different things are told apart by a rule. So being closed is not something the base
gives: it comes with a place from which less can be done. -/
theorem system_open : (system X).Open := by
  intro a b h
  by_contra n
  let q (m : Mark) : Built X := mark m
  obtain ⟨e, he⟩ := parted a b n a b .whole (fun _ => r_whole) (fun _ => r_whole) (q .whole) (q .keep)
  have := one_result ((h e (q .whole)).1 (he e).1) (he e).2
  simp [q, mark] at this

#print axioms View.hidden_iff
#print axioms View.face_open
#print axioms View.face_least
#print axioms heater_closed
#print axioms system_open
end Kamea.Here
