import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.Linarith
import Kamea.Features.SmallForms
import Kamea.Interface.Spaces

/-! # A thing given through its sides
A `Kind` has things, places to look from, and the look a thing has from each place. A look at a place
is a showing, in the sense of `Kamea/Interface/Base.lean`. Things with all the same looks are not told
apart here. A thing is *settled* if finitely many looks tell it from all the others. Three things that
can be said of a kind of thing, and what they say of its *space*, where a thing is near another if it
has the same looks from many places:

* `Margin`: no thing is settled (Husserl, *Ideas I*, §44). There are no isolated points: `margin_iff`.
* `Full`: any system of looks, each finite part of which is had by some thing, is had whole by a thing
  (our reading of §§143-144). Its limits are in it, it is closed: `full_iff`.
* `Told`: the things can be listed, as they can if each has a finite description. It is countable:
  `told_iff`.

If the places can be listed, or each has finitely many looks, not all three hold (`not_all_three`,
`not_all_three_finite`): that is Baire's theorem. Otherwise they may (`all_three`). With places that can
be listed, any two of them nearly say what the space is:

* margin and told: the rational numbers (`margin_told`, by Sierpiński's theorem);
* margin and full, with finitely many looks at a place: endless rows of yes and no (`margin_full`, by
  Brouwer's);
* full and told: the settled things are dense (`settled_dense`), and any others are limits of them.

So the functions of the six forms make up the space of rational numbers (`functions_rationals`). So do
those of any language with a margin and a text for each: this does not single out Lisp. The look at a
function called on a datum is all that comes of it, that nothing does included, which no one calling it
could see; if only answers could be seen the space would be another one.

`guess_iff` is from Gold 1967. The mathematics is standard; what is ours is what it is said of. -/
namespace Kamea.Sides
open Set Topology TopologicalSpace Filter

structure Kind where
  Thing : Type
  Place : Type
  Look : Type
  look : Thing → Place → Look

namespace Kind
variable (S : Kind)
/-- The same from these places. -/
def Agree (F : List S.Place) (t u : S.Thing) : Prop := ∀ p ∈ F, S.look t p = S.look u p
def SettledBy (F : List S.Place) (t : S.Thing) : Prop := ∀ u, S.Agree F t u → S.look t = S.look u
/-- Finitely many looks are enough. -/
def Settled (t : S.Thing) : Prop := ∃ F, S.SettledBy F t
/-- No thing is settled. -/
def Margin : Prop := ∀ t, ¬ S.Settled t
/-- Every finite part of it is had by some thing. -/
def HangsTogether (w : S.Place → S.Look) : Prop := ∀ F : List S.Place, ∃ t, ∀ p ∈ F, S.look t p = w p
def Full : Prop := ∀ w, S.HangsTogether w → ∃ t, S.look t = w
def Told : Prop := ∃ e : ℕ → S.Thing, ∀ t, ∃ n, S.look t = S.look (e n)

/-! ## The space of a kind of thing -/
/-- Looks at one place are simply the same or not. -/
instance : TopologicalSpace S.Look := ⊥
instance : DiscreteTopology S.Look := ⟨rfl⟩
/-- What the things are from all places, among all systems of looks. -/
abbrev Space : Type := range S.look
variable {S}
def point (t : S.Thing) : S.Space := ⟨S.look t, t, rfl⟩
instance [Nonempty S.Thing] : Nonempty S.Space := ⟨point (Classical.arbitrary _)⟩

/-- Near is: the same from finitely many places. -/
theorem near_iff {w : S.Place → S.Look} {V : Set (S.Place → S.Look)} :
    V ∈ 𝓝 w ↔ ∃ F : List S.Place, ∀ v, (∀ p ∈ F, v p = w p) → v ∈ V := by
  classical
  rw [nhds_pi, Filter.mem_pi]
  constructor
  · rintro ⟨I, fin, s, hs, sub⟩
    exact ⟨fin.toFinset.toList, fun v h => sub fun p hp => by
      rw [h p (by simpa using hp)]; exact mem_of_mem_nhds (hs p)⟩
  · rintro ⟨F, h⟩
    exact ⟨{p | p ∈ F}, F.finite_toSet, fun p => {w p}, fun p => by simp, fun v hv => h v fun p hp => hv p hp⟩

theorem settled_iff {t : S.Thing} : S.Settled t ↔ IsOpen {point t} := by
  constructor
  · rintro ⟨F, h⟩
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ rfl
    refine mem_nhds_subtype _ _ _ |>.2 ⟨_, near_iff.2 ⟨F, fun _ => id⟩, ?_⟩
    rintro ⟨_, u, rfl⟩ k
    exact Subtype.ext (h u fun p hp => (k p hp).symm).symm
  · intro o
    obtain ⟨V, hV, sub⟩ := mem_nhds_subtype _ _ _ |>.1 (o.mem_nhds rfl)
    obtain ⟨F, h⟩ := near_iff.1 hV
    exact ⟨F, fun u a => (congrArg Subtype.val (sub (a := point u) (h _ fun p hp => (a p hp).symm))).symm⟩
theorem margin_iff : S.Margin ↔ PerfectSpace S.Space := by
  rw [perfectSpace_iff_forall_not_isolated]
  constructor
  · rintro m ⟨_, t, rfl⟩
    exact neBot_iff.2 fun h => m t (settled_iff.2 (isOpen_singleton_iff_punctured_nhds _ |>.2 h))
  · intro h t s
    exact (h (point t)).ne (isOpen_singleton_iff_punctured_nhds _ |>.1 (settled_iff.1 s))
theorem full_iff : S.Full ↔ IsClosed (range S.look) := by
  have : ∀ w, S.HangsTogether w ↔ w ∈ closure (range S.look) := fun w => by
    rw [mem_closure_iff_nhds]
    constructor
    · intro h V hV
      obtain ⟨F, k⟩ := near_iff.1 hV; obtain ⟨t, ht⟩ := h F
      exact ⟨_, k _ ht, t, rfl⟩
    · intro h F
      obtain ⟨_, k, t, rfl⟩ := h {v | ∀ p ∈ F, v p = w p} (near_iff.2 ⟨F, fun _ => id⟩)
      exact ⟨t, k⟩
  rw [← closure_subset_iff_isClosed]
  exact forall_congr' fun w => by rw [this]; rfl
theorem told_iff [Nonempty S.Thing] : S.Told ↔ Countable S.Space := by
  constructor
  · rintro ⟨e, h⟩
    exact Function.Surjective.countable (f := fun n => point (e n)) fun ⟨_, t, k⟩ =>
      let ⟨n, hn⟩ := h t; ⟨n, Subtype.ext (hn.symm.trans k)⟩
  · intro h
    obtain ⟨e, he⟩ := exists_surjective_nat S.Space
    choose f hf using fun n => (e n).2
    exact ⟨f, fun t => let ⟨n, hn⟩ := he (point t); ⟨n, by rw [hf, hn]; rfl⟩⟩

/-! ## Not all three -/
/-- **If nothing is missing and the things are told, the settled ones are dense**: whatever finitely
many looks a thing has, a settled thing has them too. -/
theorem dense_of_baire [BaireSpace S.Space] [Nonempty S.Thing] (c : S.Told) (t : S.Thing) (F : List S.Place) :
    ∃ u, S.Agree F t u ∧ S.Settled u := by
  haveI := told_iff.1 c
  have d := dense_iUnion_interior_of_closed (f := fun x : S.Space => {x}) (fun _ => isClosed_singleton) (iUnion_of_singleton _)
  obtain ⟨V, hV, o, m⟩ := mem_nhds_iff.1 (show {x : S.Space | ∀ p ∈ F, x.1 p = S.look t p} ∈ 𝓝 (point t) from
    mem_nhds_subtype _ _ _ |>.2 ⟨_, near_iff.2 ⟨F, fun _ => id⟩, fun _ => id⟩)
  obtain ⟨y, hy, k⟩ := d.exists_mem_open o ⟨_, m⟩
  obtain ⟨x, hx⟩ := mem_iUnion.1 hy
  obtain ⟨_, u, rfl⟩ := y
  have hx : point u ∈ interior ({x} : Set S.Space) := hx
  have e : point u = x := mem_singleton_iff.1 (interior_subset hx)
  refine ⟨u, fun p hp => (hV k p hp).symm, settled_iff.2 ?_⟩
  have : interior {x} = {x} := (interior_subset).antisymm (singleton_subset_iff.2 (e ▸ hx))
  rw [e, ← this]; exact isOpen_interior

theorem baire_countable [Countable S.Place] (f : S.Full) : BaireSpace S.Space :=
  haveI := (full_iff.1 f).isCompletelyMetrizableSpace
  inferInstance
theorem baire_finite [Finite S.Look] (f : S.Full) : BaireSpace S.Space :=
  haveI : CompactSpace S.Space := isCompact_iff_compactSpace.1 (full_iff.1 f).isCompact
  inferInstance

theorem settled_dense [Countable S.Place] [Nonempty S.Thing] (f : S.Full) (c : S.Told) (t : S.Thing) (F : List S.Place) :
    ∃ u, S.Agree F t u ∧ S.Settled u :=
  haveI := baire_countable f; dense_of_baire c t F
/-- **If a margin always remains and nothing is missing, the things cannot be told**: for some, no
finite description says which it is. -/
theorem not_all_three [Countable S.Place] [Nonempty S.Thing] (m : S.Margin) (f : S.Full) : ¬ S.Told := fun c =>
  let ⟨u, _, h⟩ := settled_dense f c (Classical.arbitrary _) []; m u h
/-- However many places there are, if each has finitely many looks. -/
theorem not_all_three_finite [Finite S.Look] [Nonempty S.Thing] (m : S.Margin) (f : S.Full) : ¬ S.Told := fun c =>
  haveI := baire_finite f; let ⟨u, _, h⟩ := dense_of_baire c (Classical.arbitrary _) []; m u h

/-- The rational numbers, looked at by every continuous way of giving them whole numbers. -/
abbrev everyWay : Kind := ⟨ℚ, {f : ℚ → ℕ // Continuous f}, ℕ, fun q f => f.1 q⟩
/-- A whole number for each point, the same near it, that tells two points apart. -/
theorem tells {q r : ℚ} {U : Set ℚ} (hU : U ∈ 𝓝 q) (h : r ∉ U) : ∃ f : ℚ → ℕ, Continuous f ∧ f q ≠ f r := by
  classical
  obtain ⟨V, hV, m, sub⟩ := Spaces.countable_clopen.mem_nhds_iff.1 hU
  refine ⟨fun x => if x ∈ V then 1 else 0, ?_, by have : r ∉ V := fun k => h (sub k); simp [m, this]⟩
  exact continuous_const.if (fun a ha => by simp [IsClopen.frontier_eq hV] at ha) continuous_const
/-- **With places that cannot be listed, all three can hold.** -/
theorem all_three : everyWay.Margin ∧ everyWay.Full ∧ everyWay.Told := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro q ⟨F, h⟩
    have near : {r | ∀ f ∈ F, f.1 q = f.1 r} ∈ 𝓝 q := by
      have : {r | ∀ f ∈ F, f.1 q = f.1 r} = ⋂ f ∈ {f | f ∈ F}, f.1 ⁻¹' {f.1 q} := by ext; simp [eq_comm]
      rw [this]
      exact (biInter_mem F.finite_toSet).2 fun f _ => ((isOpen_discrete _).preimage f.2).mem_nhds rfl
    obtain ⟨r, hr, ne⟩ := (inferInstance : (𝓝[≠] q).NeBot).nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds near) self_mem_nhdsWithin)
    obtain ⟨f, hf, d⟩ := tells (isOpen_compl_singleton.mem_nhds fun e => ne e.symm : {r}ᶜ ∈ 𝓝 q) (fun k => k rfl)
    exact d (congrFun (h r hr) ⟨f, hf⟩)
  · intro w h
    by_contra none; push_neg at none
    have : ∀ q : ℚ, ∃ f : everyWay.Place, f.1 q ≠ w f := fun q => by
      by_contra k; push_neg at k; exact none q (funext k)
    choose f hf using this
    obtain ⟨e, he⟩ := exists_surjective_nat ℚ
    have ex : ∀ q, ∃ n, (f (e n)).1 q ≠ w (f (e n)) := fun q => let ⟨n, k⟩ := he q; ⟨n, by rw [k]; exact hf q⟩
    -- which of the listed ways is the first to go wrong at a point
    let g : ℚ → ℕ := fun q => Nat.find (ex q)
    have cg : Continuous g := by
      refine continuous_iff_continuousAt.2 fun q => tendsto_nhds_of_eventually_eq ?_
      have : ∀ᶠ r in 𝓝 q, ∀ n ∈ Iic (g q), (f (e n)).1 r = (f (e n)).1 q :=
        (eventually_all_finite (finite_Iic _)).2 fun n _ => ((isOpen_discrete _).preimage (f (e n)).2).mem_nhds (show q ∈ _ ⁻¹' {(f (e n)).1 q} from rfl)
      filter_upwards [this] with r hr
      refine (Nat.find_eq_iff _).2 ⟨by rw [hr _ (by simp)]; exact Nat.find_spec (ex q), fun n hn => ?_⟩
      rw [hr n hn.le]; exact Nat.find_min (ex q) hn
    obtain ⟨t, ht⟩ := h [⟨g, cg⟩, f (e (w ⟨g, cg⟩))]
    have h1 : g t = w ⟨g, cg⟩ := ht ⟨g, cg⟩ List.mem_cons_self
    have h2 := ht (f (e (w ⟨g, cg⟩))) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    have h3 : (f (e (g t))).1 t ≠ w (f (e (g t))) := Nat.find_spec (ex t)
    rw [h1] at h3; exact h3 h2
  · obtain ⟨e, he⟩ := exists_surjective_nat ℚ
    exact ⟨e, fun q => let ⟨n, k⟩ := he q; ⟨n, by rw [k]⟩⟩

/-! ## What each two make -/
/-- The space is that of the rational numbers. (Said here once, for any kind: where the looks are
themselves of a sort that has a topology, Lean might otherwise take that one.) -/
def IsRationals (S : Kind) : Prop := Nonempty (S.Space ≃ₜ ℚ)
/-- **Margin and told: the rational numbers.** -/
theorem margin_told [Countable S.Place] [Nonempty S.Thing] (m : S.Margin) (c : S.Told) : S.IsRationals :=
  haveI := margin_iff.1 m; haveI := told_iff.1 c
  Spaces.rationals S.Space
/-- **Margin and full, with finitely many looks at a place: endless rows of yes and no.** -/
theorem margin_full [Countable S.Place] [Finite S.Look] [Nonempty S.Thing] (m : S.Margin) (f : S.Full) :
    Nonempty (S.Space ≃ₜ (ℕ → Bool)) :=
  haveI := margin_iff.1 m
  haveI : CompactSpace S.Space := isCompact_iff_compactSpace.1 (full_iff.1 f).isCompact
  Spaces.cantor S.Space
/-- Endless variety gives a thing that is never settled, if nothing is missing and each place has
finitely many looks. -/
theorem one_unsettled [Finite S.Look] (f : S.Full) (inf : (range S.look).Infinite) : ∃ t, ¬ S.Settled t := by
  by_contra all; push_neg at all
  refine inf ((full_iff.1 f).isCompact.finite ⟨discreteTopology_iff_isOpen_singleton.2 ?_⟩)
  rintro ⟨_, t, rfl⟩; exact settled_iff.1 (all t)

/-- The looks from the first `n` places. -/
def seen (pl : ℕ → S.Place) (t : S.Thing) (n : ℕ) : List S.Look := (List.range n).map fun i => S.look t (pl i)
/-- **A method of guessing that is right about every thing from some look on** exists just when the
things can be told. It need never be known that the point has come. -/
theorem guess_iff [Countable S.Look] {pl : ℕ → S.Place} (hpl : Function.Surjective pl) :
    (∃ g : List S.Look → S.Thing, ∀ t, ∃ N, ∀ n ≥ N, S.look t = S.look (g (seen pl t n))) ↔ S.Told := by
  classical
  constructor
  · rintro ⟨g, h⟩
    obtain ⟨c, hc⟩ := exists_surjective_nat (List S.Look)
    refine ⟨g ∘ c, fun t => ?_⟩
    obtain ⟨N, h⟩ := h t; obtain ⟨k, hk⟩ := hc (seen pl t N)
    exact ⟨k, by simpa [hk] using h N le_rfl⟩
  · rintro ⟨e, he⟩
    refine ⟨fun l => if h : ∃ k, seen pl (e k) l.length = l then e (Nat.find h) else e 0, fun t => ?_⟩
    let k := Nat.find (he t)
    have hk : S.look t = S.look (e k) := Nat.find_spec (he t)
    have far : ∀ j < k, ∃ i, S.look t (pl i) ≠ S.look (e j) (pl i) := fun j hj => by
      have := Nat.find_min (he t) hj
      obtain ⟨p, d⟩ := Function.ne_iff.1 this; obtain ⟨i, rfl⟩ := hpl p; exact ⟨i, d⟩
    choose! i hi using far
    refine ⟨(Finset.range k).sup i + 1, fun n hn => ?_⟩
    have len : (seen pl t n).length = n := by simp [seen]
    have good : seen pl (e k) (seen pl t n).length = seen pl t n := by
      rw [len]; exact List.map_congr_left fun j _ => (congrFun hk (pl j)).symm
    have ex : ∃ j, seen pl (e j) (seen pl t n).length = seen pl t n := ⟨k, good⟩
    have : Nat.find ex = k := by
      refine (Nat.find_eq_iff ex).2 ⟨good, fun j hj h => hi j hj ?_⟩
      rw [len] at h
      have lt : i j < n := by
        have : i j ≤ (Finset.range k).sup i := Finset.le_sup (by simpa using hj)
        omega
      exact (List.map_inj_left.1 h (i j) (by simpa using lt)).symm
    simp only [dif_pos ex, this]; exact hk
end Kind
open Kind

/-! ## Margin and full, but not told -/
/-- Every endless row of yes and no. -/
abbrev streams : Kind := ⟨ℕ → Bool, ℕ, Bool, fun t n => t n⟩
theorem streams_margin : streams.Margin := by
  rintro t ⟨F, h⟩
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (F : List ℕ).toFinset
  have := congrFun (h (Function.update t n (!(t n))) fun p hp => by
    have : p ≠ n := fun e => hn (by simpa [e] using hp)
    exact (Function.update_of_ne this _ _).symm) n
  simp [streams] at this
theorem streams_full : streams.Full := fun w _ => ⟨w, rfl⟩

/-! ## Full and told, with one thing never settled -/
/-- How far a row of marks goes: `some n`, it stops after `n`; `none`, it never does. -/
abbrev counts : Kind := ⟨Option ℕ, ℕ, Bool, fun t p => match t with | none => true | some n => decide (p < n)⟩
theorem counts_told : counts.Told :=
  let ⟨e, h⟩ := exists_surjective_nat (Option ℕ)
  ⟨e, fun t => let ⟨n, k⟩ := h t; ⟨n, by rw [k]⟩⟩
theorem counts_full : counts.Full := by
  classical
  intro w h
  by_cases a : ∃ n, w n = false
  · refine ⟨some (Nat.find a), funext fun p => ?_⟩
    obtain ⟨t, ht⟩ := h [p, Nat.find a]
    have h1 := ht p (by simp); have h2 := ht (Nat.find a) (by simp)
    rw [Nat.find_spec a] at h2
    change decide (p < Nat.find a) = w p
    by_cases l : p < Nat.find a
    · have := Nat.find_min a l; simpa [l] using this
    · cases t with
      | none => cases h2
      | some n =>
        rw [← h1]
        have : ¬ Nat.find a < n := of_decide_eq_false h2
        change decide _ = decide _
        rw [decide_eq_false l, decide_eq_false fun k => l (lt_of_lt_of_le k (not_lt.1 this))]
  · push_neg at a; exact ⟨none, funext fun p => by simpa [counts] using (a p)⟩
/-- Every one that stops is settled ... -/
theorem counts_settled (n : ℕ) : counts.Settled (some n) := by
  refine ⟨[n - 1, n], fun u h => funext fun p => ?_⟩
  have h1 : counts.look (some n) (n-1) = counts.look u (n-1) := h (n-1) (by simp)
  have h2 : counts.look (some n) n = counts.look u n := h n (by simp)
  cases u with
  | none => simp [counts] at h2
  | some k =>
    simp only [counts, decide_eq_decide] at h1 h2 ⊢; omega
/-- ... and only the one that never stops is not. -/
theorem counts_unsettled : ¬ counts.Settled none := by
  rintro ⟨F, h⟩
  have := congrFun (h (some ((F : List ℕ).foldr max 0 + 1)) fun p hp => by
    have : ∀ (F : List ℕ), p ∈ F → p ≤ F.foldr max 0 := by
      intro F; induction F with
      | nil => simp
      | cons a F i => intro h; rcases List.mem_cons.1 h with rfl | h <;> simp [*]
    have := this F hp
    simp [counts]; omega) ((F : List ℕ).foldr max 0 + 1)
  simp [counts] at this

/-! ## Functions and data of the six forms -/
section Forms
open Kamea.Small Kamea.Small.Values Kamea.Features
/-- A function, and what comes of calling it on each datum. -/
abbrev functions : Kind where
  Thing := {v : Val // Made v ∧ ∃ b ρ, v = .fn b ρ}
  Place := Data
  Look := Data → Prop
  look f d := fun r => App f.1 d.toVal r.toVal
/-- `nil` on `d`, and a pair on any other data. -/
def isIt : Data → Prog
  | .nil => .split (.var 0) .nil (.cons .nil .nil)
  | .pair x y => .split (.var 0) (.cons .nil .nil)
      (.split (.app (.lam (isIt x)) (.var 1)) (.app (.lam (isIt y)) (.var 0)) (.cons .nil .nil))
theorem isIt_closed : ∀ d k, closedAt (k+1) (isIt d)
  | .nil, k => by simp [isIt, closedAt]
  | .pair x y, k => ⟨by simp [closedAt], by simp [closedAt], ⟨isIt_closed x _, by simp [closedAt]⟩, ⟨isIt_closed y _, by simp [closedAt]⟩, by simp [closedAt]⟩
theorem isIt_yes : ∀ d σ, Ev (.cons d.toVal σ) (isIt d) .nil
  | .nil, _ => .none (.var rfl) .nil
  | .pair x y, _ => .some (.var rfl) (.none (.app .lam (.var rfl) (isIt_yes x _)) (.app .lam (.var rfl) (isIt_yes y _)))
theorem isIt_no : ∀ d e σ, e ≠ d → Ev (.cons (Data.toVal e) σ) (isIt d) (.pair .nil .nil)
  | .nil, .nil, _, h => absurd rfl h
  | .nil, .pair _ _, _, _ => .some (.var rfl) (.cons .nil .nil)
  | .pair _ _, .nil, _, _ => .none (.var rfl) (.cons .nil .nil)
  | .pair x y, .pair a b, _, h => by
    by_cases k : a = x
    · subst k
      exact .some (.var rfl) (.none (.app .lam (.var rfl) (isIt_yes a _)) (.app .lam (.var rfl) (isIt_no y b _ fun e => h (by rw [e]))))
    · exact .some (.var rfl) (.some (.app .lam (.var rfl) (isIt_no x a _ k)) (.cons .nil .nil))

/-- **Of a function a margin always remains.** Whatever finitely many data it has been called on,
another function does the same on those and not on some other. -/
theorem functions_margin : functions.Margin := by
  classical
  rintro ⟨v, mv, bv, ρv, ev⟩ ⟨F, h⟩
  -- a datum not yet tried
  have : Infinite Data := Infinite.of_injective (fun n : ℕ => Nat.rec Data.nil (fun _ d => .pair .nil d) n) (by
    intro a; induction a with
    | zero => intro b h; cases b with | zero => rfl | succ b => cases h
    | succ a i => intro b h; cases b with | zero => cases h | succ b => injection h with _ h; rw [i h])
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset (F : List Data).toFinset
  -- something `v` does not give there
  obtain ⟨c, hc⟩ : ∃ c : Data, ¬ App v d.toVal c.toVal := by
    by_contra a; push_neg at a
    have := sm_inj ((a .nil).one (a (.pair .nil .nil))); cases this
  let b : Prog := .split (.app (.lam (isIt d)) (.var 0)) (.app (.lam (text c)) .nil) (.app (.var 3) (.var 2))
  let g : Val := .fn b (.cons v .nil)
  have mg : Made g := by
    have m1 : Made (.fn (.lam b) .nil) := ⟨.lam (.lam b), by simp [b, closedAt, isIt_closed, text_closed], .lam⟩
    exact sm_made m1 mv ⟨_, _, rfl, .lam⟩
  have at_d : App g d.toVal c.toVal :=
    ⟨_, _, rfl, .none (.app .lam (.var rfl) (isIt_yes d _)) (.app .lam .nil (text_is _ _))⟩
  have off : ∀ e : Data, e ≠ d → ∀ r, App g e.toVal r ↔ App v e.toVal r := by
    intro e ne r
    have no : Ev (.cons e.toVal (.cons v .nil)) (.app (.lam (isIt d)) (.var 0)) (.pair .nil .nil) :=
      .app .lam (.var rfl) (isIt_no d e _ ne)
    constructor
    · rintro ⟨_, _, q, k⟩
      obtain ⟨q1, q2⟩ := Val.fn.inj q; rw [← q1, ← q2] at k
      change Ev _ (.split (.app (.lam (isIt d)) (.var 0)) (.app (.lam (text c)) .nil) (.app (.var 3) (.var 2))) r at k
      cases k with
      | none a _ => cases a.one no
      | some a k =>
        cases a.one no
        cases k with | app a1 a2 a3 =>
        cases a1 with | var e1 => cases a2 with | var e2 =>
        injection e1 with e1; injection e2 with e2; subst e2; exact ⟨_, _, e1, a3⟩
    · rintro ⟨_, _, q, k⟩
      exact ⟨_, _, rfl, .some no (.app (.var (congrArg some q)) (.var rfl) k)⟩
  have same := congrFun (h ⟨g, mg, _, _, rfl⟩ fun e he => funext fun r => propext
    (off e (fun q => hd (by simpa [q] using he)) r.toVal).symm) d
  exact hc ((congrFun same c).mpr at_d)

deriving instance Countable for Prog
deriving instance Countable for Data
instance : Countable functions.Thing := by
  have : ∀ v : functions.Thing, ∃ p : Prog, Ev .nil p v.1 := fun v => let ⟨p, _, h⟩ := v.2.1; ⟨p, h⟩
  choose p hp using this
  exact Function.Injective.countable (f := p) fun a b e => Subtype.ext ((hp a).one (e ▸ hp b))
def aFunction : functions.Thing := ⟨.fn (.var 0) .nil, ⟨.lam (.var 0), by simp [closedAt], .lam⟩, _, _, rfl⟩
/-- Every function has a text. -/
theorem functions_told : functions.Told :=
  haveI : Nonempty functions.Thing := ⟨aFunction⟩
  let ⟨e, h⟩ := exists_surjective_nat functions.Thing
  ⟨e, fun t => let ⟨n, k⟩ := h t; ⟨n, by rw [k]⟩⟩
/-- **The functions, as told apart by calls, make up the space of rational numbers.** -/
theorem functions_rationals : functions.IsRationals :=
  haveI : Countable functions.Place := inferInstanceAs (Countable Data)
  haveI : Nonempty functions.Thing := ⟨aFunction⟩
  margin_told functions_margin functions_told
/-- **So not every system of answers that hangs together is a function's.** -/
theorem functions_not_full : ¬ functions.Full := fun f =>
  haveI : Countable functions.Place := inferInstanceAs (Countable Data)
  haveI : Nonempty functions.Thing := ⟨aFunction⟩
  not_all_three functions_margin f functions_told

/-- A datum, and what programs give for it. -/
abbrev data : Kind := ⟨Data, Prog, Data → Prop, fun d P r => Ev (.cons d.toVal .nil) P r.toVal⟩
/-- **One look settles a datum**, if it is the right one. -/
theorem data_settled (d : Data) : ∃ P, data.SettledBy [P] d := by
  refine ⟨rc d, fun u h => ?_⟩
  have k : Ev (.cons (Data.toVal u) .nil) (rc d) Data.nil.toVal := (congrFun (h (rc d) (by simp)) Data.nil).mp (rc_yes d _)
  have e : u = d := sm_inj (rc_no d k)
  subst e; rfl
end Forms

/-! ## Flat things and their shadows -/
/-- A flat thing, and the shadow it casts on a line when lit across it, for each way the line may lie. -/
abbrev shadows : Kind := ⟨Set (ℝ × ℝ), ℝ, Set ℝ, fun A θ => (fun x => x.1 * Real.cos θ + x.2 * Real.sin θ) '' A⟩
def disc : Set (ℝ × ℝ) := {x | x.1^2 + x.2^2 ≤ 1}
def rim : Set (ℝ × ℝ) := {x | x.1^2 + x.2^2 = 1}
theorem shadow_disc (θ : ℝ) {x : ℝ × ℝ} (h : x ∈ disc) : |x.1 * Real.cos θ + x.2 * Real.sin θ| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  have h : x.1^2 + x.2^2 ≤ 1 := h
  nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (x.1 * Real.sin θ - x.2 * Real.cos θ)]
theorem on_disc (θ : ℝ) {s : ℝ} (h : |s| ≤ 1) : ∃ x ∈ rim, x.1 * Real.cos θ + x.2 * Real.sin θ = s := by
  obtain ⟨a, b⟩ := abs_le.1 h
  refine ⟨(Real.cos (θ + Real.arccos s), Real.sin (θ + Real.arccos s)), by simp [rim], ?_⟩
  have := Real.cos_sub (θ + Real.arccos s) θ
  rw [add_sub_cancel_left, Real.cos_arccos a b] at this
  exact this.symm
theorem rim_sub : rim ⊆ disc := fun _ h => le_of_eq h
/-- **All sides together may leave something out**: a full disc and an empty ring cast the same shadow
from everywhere. -/
theorem hollow : shadows.look disc = shadows.look rim ∧ disc ≠ rim := by
  constructor
  · funext θ
    apply Set.Subset.antisymm
    · rintro _ ⟨x, h, rfl⟩; exact on_disc θ (shadow_disc θ h)
    · exact Set.image_mono rim_sub
  · intro e
    have : ((0, 0) : ℝ × ℝ) ∈ rim := e ▸ (by simp [disc])
    simp [rim] at this
/-- **No finite number of shadows settles a disc.** -/
theorem disc_unsettled : ¬ shadows.Settled disc := by
  rintro ⟨F, h⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, ∀ θ ∈ (F : List ℝ), Real.sin (u - θ) ≠ 0 := by
    by_contra a; push_neg at a
    have : (Set.univ : Set ℝ) ⊆ ⋃ θ ∈ {θ | θ ∈ (F : List ℝ)}, Set.range fun n : ℤ => θ + n * Real.pi := by
      intro u _
      obtain ⟨θ, m, e⟩ := a u
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 e
      simp only [Set.mem_iUnion]; exact ⟨θ, m, n, by simp only; linarith⟩
    exact Set.not_countable_univ (((List.finite_toSet (F : List ℝ)).countable.biUnion fun _ _ => Set.countable_range _).mono this)
  obtain ⟨r, r1, hr⟩ : ∃ r : ℝ, 1 < r ∧ ∀ θ ∈ (F : List ℝ), r * |Real.cos (u - θ)| ≤ 1 := by
    clear h
    generalize (F : List ℝ) = F at hu ⊢
    induction F with
    | nil => exact ⟨2, by norm_num, by simp⟩
    | cons θ F i =>
      obtain ⟨r, r1, hr⟩ := i fun θ h => hu θ (by simp [h])
      have c1 : |Real.cos (u - θ)| < 1 := by
        rw [← sq_lt_one_iff_abs_lt_one]
        have := Real.sin_sq_add_cos_sq (u - θ); have := pow_pos (abs_pos.2 (hu θ (by simp))) 2
        rw [sq_abs] at this; linarith
      have c0 := abs_nonneg (Real.cos (u - θ))
      refine ⟨min r (2 - |Real.cos (u - θ)|), lt_min r1 (by linarith), fun φ m => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · nlinarith [mul_le_mul_of_nonneg_right (min_le_right r (2 - |Real.cos (u - φ)|)) c0, sq_nonneg (|Real.cos (u - φ)| - 1)]
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (hr φ m)
  let p : ℝ × ℝ := (r * Real.cos u, r * Real.sin u)
  have hp : ∀ θ, p.1 * Real.cos θ + p.2 * Real.sin θ = r * Real.cos (u - θ) := fun θ => by
    rw [Real.cos_sub]; simp only [p]; ring
  have same := congrFun (h (disc ∪ {p}) fun θ m => by
    apply Set.Subset.antisymm (Set.image_mono Set.subset_union_left)
    rintro _ ⟨x, hx | rfl, rfl⟩
    · exact ⟨x, hx, rfl⟩
    · obtain ⟨y, hy, e⟩ := on_disc θ (s := p.1 * Real.cos θ + p.2 * Real.sin θ) (by
        rw [hp, abs_mul, abs_of_pos (by linarith)]; exact hr θ m)
      exact ⟨y, rim_sub hy, e⟩) u
  have : r ∈ shadows.look disc u := by
    rw [same]; exact ⟨p, by simp, by have := hp u; simpa using this⟩
  obtain ⟨x, hx, e⟩ := this
  have := shadow_disc u hx; rw [show x.1 * Real.cos u + x.2 * Real.sin u = r from e, abs_of_pos (by linarith)] at this
  linarith
/-- **Two settle a point.** -/
theorem point_settled (a : ℝ × ℝ) : shadows.SettledBy [(0:ℝ), Real.pi / 2] {a} := by
  intro B h
  have h1 : _ '' _ = _ '' B := h (0:ℝ) (by simp)
  have h2 : _ '' _ = _ '' B := h (Real.pi / 2) (by simp)
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    zero_add, Set.image_singleton] at h1 h2
  have all : ∀ x ∈ B, x = a := fun x hx => by
    have e1 : x.1 ∈ ({a.1} : Set ℝ) := by rw [h1]; exact ⟨x, hx, rfl⟩
    have e2 : x.2 ∈ ({a.2} : Set ℝ) := by rw [h2]; exact ⟨x, hx, rfl⟩
    exact Prod.ext e1 e2
  have ⟨x, hx, _⟩ : a.1 ∈ Prod.fst '' B := by rw [← h1]; rfl
  have e : B = {a} := Set.eq_singleton_iff_unique_mem.2 ⟨all x hx ▸ hx, all⟩
  subst e; rfl

#print axioms not_all_three
#print axioms not_all_three_finite
#print axioms all_three
#print axioms settled_dense
#print axioms margin_told
#print axioms margin_full
#print axioms one_unsettled
#print axioms guess_iff
#print axioms streams_margin
#print axioms counts_full
#print axioms counts_settled
#print axioms counts_unsettled
#print axioms functions_margin
#print axioms functions_rationals
#print axioms functions_not_full
#print axioms data_settled
#print axioms hollow
#print axioms disc_unsettled
#print axioms point_settled
end Kamea.Sides
