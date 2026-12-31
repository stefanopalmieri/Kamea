import Mathlib.Topology.Perfect
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Instances.Rat
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Module.Cardinality

/-! # Two spaces known by what they are like
Two classical theorems, used in `Kamea/Interface/Sides.lean`. For a nonempty metrizable space with no
isolated points:

* `rationals` (Sierpiński 1920): if it is countable, it is the space of rational numbers;
* `cantor` (Brouwer 1910): if it is compact and totally disconnected, it is the space of endless rows
  of yes and no.

Both come from one construction, a `Cut`. The space is cut in two, each piece again, and so on; the
`n`th cut leaves no piece partly in and partly out of the `n`th set of a basis. A point is then known by
the row of sides it falls on (`Cut.embedding`). If the space is compact, every row is a point's. If it is
countable, and the side with the earliest point of a piece is always called `false`, the rows had are
those which are `false` from some place on.

The theorems are standard. We did not find them in Mathlib in this form. -/
namespace Kamea.Spaces
open Set Topology TopologicalSpace Filter

/-- A way of cutting any piece in two. -/
structure Cut (X : Type*) [TopologicalSpace X] where
  U : ℕ → Set X
  near : ∀ x, ∀ V ∈ 𝓝 x, ∃ n, x ∈ U n ∧ U n ⊆ V
  /-- A point of the piece, and the side it is on. -/
  pick : Set X → X
  side : ℕ → Set X → Set X
  pick_mem : ∀ {C}, C.Nonempty → pick C ∈ C
  pick_side : ∀ {C}, IsClopen C → C.Nonempty → ∀ n, pick C ∈ side n C
  sub : ∀ {C}, IsClopen C → C.Nonempty → ∀ n, side n C ⊆ C
  clopen : ∀ {C}, IsClopen C → C.Nonempty → ∀ n, IsClopen (side n C)
  rest : ∀ {C}, IsClopen C → C.Nonempty → ∀ n, (C \ side n C).Nonempty
  decides : ∀ {C}, IsClopen C → C.Nonempty → ∀ n, ∀ x ∈ C, ∀ y ∈ C,
    (x ∈ side n C ↔ y ∈ side n C) → x ∈ U n → y ∈ U n

namespace Cut
variable {X : Type*} [TopologicalSpace X] (K : Cut X)

/-- The piece reached by a row of sides. -/
def piece (b : ℕ → Bool) : ℕ → Set X
  | 0 => univ
  | n+1 => if b n then piece b n \ K.side n (piece b n) else K.side n (piece b n)

theorem piece_ok [Nonempty X] (b : ℕ → Bool) : ∀ n, IsClopen (K.piece b n) ∧ (K.piece b n).Nonempty
  | 0 => ⟨isClopen_univ, univ_nonempty⟩
  | n+1 => by
    obtain ⟨c, e⟩ := piece_ok b n
    rw [piece]; split
    · exact ⟨c.diff (K.clopen c e n), K.rest c e n⟩
    · exact ⟨K.clopen c e n, _, K.pick_side c e n⟩

theorem piece_succ [Nonempty X] (b : ℕ → Bool) (n : ℕ) : K.piece b (n+1) ⊆ K.piece b n := by
  obtain ⟨c, e⟩ := K.piece_ok b n
  rw [piece]; split
  · exact diff_subset
  · exact K.sub c e n
theorem piece_anti [Nonempty X] (b : ℕ → Bool) : Antitone (K.piece b) := antitone_nat_of_succ_le (K.piece_succ b)

theorem mem_succ [Nonempty X] {b : ℕ → Bool} {n : ℕ} {x : X} :
    x ∈ K.piece b (n+1) ↔ x ∈ K.piece b n ∧ (b n = false ↔ x ∈ K.side n (K.piece b n)) := by
  obtain ⟨c, e⟩ := K.piece_ok b n
  have : x ∈ K.side n (K.piece b n) → x ∈ K.piece b n := fun h => K.sub c e n h
  rw [piece]; cases b n
  · simp; tauto
  · simp

theorem piece_congr {b c : ℕ → Bool} : ∀ {n}, (∀ i < n, b i = c i) → K.piece b n = K.piece c n
  | 0, _ => rfl
  | n+1, h => by rw [piece, piece, piece_congr fun i hi => h i (by omega), h n (by omega)]

open Classical in
/-- The piece a point is in, and the row of sides it falls on. -/
noncomputable def home (x : X) : ℕ → Set X
  | 0 => univ
  | n+1 => if x ∈ K.side n (home x n) then K.side n (home x n) else home x n \ K.side n (home x n)
open Classical in
noncomputable def code (x : X) (n : ℕ) : Bool := decide (x ∉ K.side n (K.home x n))

theorem home_eq (x : X) : ∀ n, K.home x n = K.piece (K.code x) n
  | 0 => rfl
  | n+1 => by
    rw [home, piece, ← home_eq x n]
    by_cases h : x ∈ K.side n (K.home x n) <;> simp [code, h]
theorem code_false {x : X} {n : ℕ} : K.code x n = false ↔ x ∈ K.side n (K.piece (K.code x) n) := by
  rw [← home_eq]; simp [code]
variable [Nonempty X]
theorem mem_code (x : X) : ∀ n, x ∈ K.piece (K.code x) n
  | 0 => mem_univ x
  | n+1 => K.mem_succ.2 ⟨mem_code x n, K.code_false⟩
/-- A point falls on one row only. -/
theorem code_unique {x : X} {b : ℕ → Bool} : ∀ {n}, x ∈ K.piece b n → ∀ i < n, K.code x i = b i
  | 0, _, i, h => by omega
  | n+1, h, i, hi => by
    obtain ⟨h1, h2⟩ := K.mem_succ.1 h
    have ih := code_unique h1
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with l | rfl
    · exact ih i l
    · have := K.code_false (x := x) (n := i)
      rw [K.piece_congr ih, ← h2] at this
      cases h : K.code x i <;> cases k : b i <;> simp_all

theorem continuous_code : Continuous K.code := by
  refine continuous_pi fun n => continuous_iff_continuousAt.2 fun x => ?_
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [(K.piece_ok (K.code x) (n+1)).1.isOpen.mem_nhds (K.mem_code x _)] with y hy
  exact K.code_unique hy n (by omega)

/-- Points on the same side of the first cuts are alike as to the `n`th set. -/
theorem near_code {x y : X} {n : ℕ} (h : ∀ i ≤ n, K.code y i = K.code x i) (hx : x ∈ K.U n) : y ∈ K.U n := by
  obtain ⟨c, e⟩ := K.piece_ok (K.code x) n
  have hp := K.piece_congr (n := n) fun i hi => h i hi.le
  refine K.decides c e n x (K.mem_code x n) y (hp ▸ K.mem_code y n) ?_ hx
  rw [← K.code_false, ← h n le_rfl, K.code_false, hp]

theorem embedding [T1Space X] : IsEmbedding K.code := by
  have key : ∀ x, ∀ V ∈ 𝓝 x, ∃ n, ∀ y, (∀ i ≤ n, K.code y i = K.code x i) → y ∈ V := fun x V hV =>
    let ⟨n, h1, h2⟩ := K.near x V hV
    ⟨n, fun _ h => h2 (K.near_code h h1)⟩
  refine ⟨isInducing_iff_nhds.2 fun x => le_antisymm K.continuous_code.continuousAt.le_comap fun V hV => ?_, fun x y h => ?_⟩
  · obtain ⟨n, h⟩ := key x V hV
    refine ⟨⋂ i ∈ Iic n, (fun b : ℕ → Bool => b i) ⁻¹' {K.code x i}, ?_, fun y hy => h y (by simpa using hy)⟩
    exact ((finite_Iic n).isOpen_biInter fun i _ => (isOpen_discrete _).preimage (continuous_apply i)).mem_nhds (by simp)
  · by_contra ne
    obtain ⟨n, k⟩ := key y {x}ᶜ (isOpen_compl_singleton.mem_nhds fun e => ne e.symm)
    exact k x (fun i _ => congrFun h i) rfl

/-- Each point of a compact space falls on a row, and each row is had. -/
theorem range_compact [CompactSpace X] : range K.code = univ := by
  refine eq_univ_of_forall fun b => ?_
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (K.piece b)
    (K.piece_succ b) (fun n => (K.piece_ok b n).2) isCompact_univ fun n => (K.piece_ok b n).1.isClosed
  exact ⟨x, funext fun n => K.code_unique (mem_iInter.1 hx (n+1)) n (by omega)⟩

/-- Rows that are `false` from some place on. -/
abbrev Tail : Set (ℕ → Bool) := {b | ∃ N, ∀ n ≥ N, b n = false}
/-- If the earliest point of a piece is the one picked, the rows had are those `false` from some place on. -/
theorem range_countable [T1Space X] (e : X → ℕ) (inj : Function.Injective e)
    (least : ∀ C : Set X, ∀ y ∈ C, e (K.pick C) ≤ e y) : range K.code = Tail := by
  ext b; constructor
  · rintro ⟨x, rfl⟩
    have sep : ∀ y, y ≠ x → ∃ n, y ∉ K.piece (K.code x) n := fun y ne => by
      by_contra h; push_neg at h
      exact ne (K.embedding.injective (funext fun n => K.code_unique (h (n+1)) n (by omega)))
    have fin : {y | e y < e x}.Finite := (finite_Iio (e x)).preimage inj.injOn
    choose! m hm using sep
    refine ⟨fin.toFinset.sup m, fun n hn => ?_⟩
    obtain ⟨c, ne⟩ := K.piece_ok (K.code x) n
    have : K.pick (K.piece (K.code x) n) = x := by
      by_contra d
      have lt := lt_of_le_of_ne (least _ x (K.mem_code x n)) fun q => d (inj q)
      exact hm _ d (K.piece_anti _ ((Finset.le_sup (f := m) (fin.mem_toFinset.2 lt)).trans hn) (K.pick_mem ne))
    rw [K.code_false]
    have := K.pick_side c ne n; simp_all
  · rintro ⟨N, h⟩
    have all : ∀ k, K.pick (K.piece b (N+k)) = K.pick (K.piece b N) := by
      intro k; induction k with
      | zero => rfl
      | succ k i =>
        obtain ⟨c, ne⟩ := K.piece_ok b (N+k)
        have s : K.piece b (N+k+1) = K.side (N+k) (K.piece b (N+k)) := by rw [piece, h _ (by omega)]; simp
        rw [← i]
        refine inj (le_antisymm (least _ _ ?_) (least _ _ ?_))
        · rw [← add_assoc, s]; exact K.pick_side c ne _
        · exact K.piece_succ _ _ (K.pick_mem (K.piece_ok b _).2)
    refine ⟨K.pick (K.piece b N), funext fun n => K.code_unique (n := N + (n+1)) ?_ n (by omega)⟩
    rw [← all (n+1)]; exact K.pick_mem (K.piece_ok b _).2
end Cut

section Make
variable {X : Type*} [TopologicalSpace X] [T1Space X] [PerfectSpace X]
/-- A piece can be cut in two, and with regard to any clopen set. -/
theorem cut_one {U : ℕ → Set X} (hU : ∀ n, IsClopen (U n)) (near : ∀ x, ∀ V ∈ 𝓝 x, ∃ n, x ∈ U n ∧ U n ⊆ V)
    {C : Set X} (hC : IsClopen C) {p : X} (hp : p ∈ C) (n : ℕ) : ∃ D ⊆ C, IsClopen D ∧ p ∈ D ∧ (C \ D).Nonempty ∧
      ∀ x ∈ C, ∀ y ∈ C, (x ∈ D ↔ y ∈ D) → x ∈ U n → y ∈ U n := by
  by_cases h : (∃ q ∈ C, q ∈ U n) ∧ ∃ q ∈ C, q ∉ U n
  · obtain ⟨⟨q, hq, qu⟩, r, hr, ru⟩ := h
    by_cases pu : p ∈ U n
    · exact ⟨C ∩ U n, inter_subset_left, hC.inter (hU n), ⟨hp, pu⟩, ⟨r, hr, fun k => ru k.2⟩, fun x hx y hy k u => (k.1 ⟨hx, u⟩).2⟩
    · exact ⟨C \ U n, diff_subset, hC.diff (hU n), ⟨hp, pu⟩, ⟨q, hq, fun k => k.2 qu⟩, fun x hx y hy k u => by
        by_contra v; exact (k.2 ⟨hy, v⟩).2 u⟩
  · obtain ⟨q, ⟨hq, ne⟩⟩ := (PerfectSpace.not_isolated p).nonempty_of_mem
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hC.isOpen.mem_nhds hp)) self_mem_nhdsWithin)
    obtain ⟨m, h1, h2⟩ := near p {q}ᶜ (isOpen_compl_singleton.mem_nhds fun e => ne e.symm)
    refine ⟨C ∩ U m, inter_subset_left, hC.inter (hU m), ⟨hp, h1⟩, ⟨q, hq, fun k => h2 k.2 rfl⟩, fun x hx y hy _ u => ?_⟩
    by_contra v; exact h ⟨⟨x, hx, u⟩, y, hy, v⟩

open Classical in
/-- Cuts that always keep hold of the point picked. -/
noncomputable def Cut.make {U : ℕ → Set X} (hU : ∀ n, IsClopen (U n)) (near : ∀ x, ∀ V ∈ 𝓝 x, ∃ n, x ∈ U n ∧ U n ⊆ V)
    (pick : Set X → X) (pm : ∀ {C}, C.Nonempty → pick C ∈ C) : Cut X where
  U := U
  near := near
  pick := pick
  pick_mem := pm
  side n C := if h : IsClopen C ∧ C.Nonempty then (cut_one hU near h.1 (pm h.2) n).choose else C
  pick_side c e n := by rw [dif_pos ⟨c, e⟩]; exact (cut_one hU near c (pm e) n).choose_spec.2.2.1
  sub c e n := by rw [dif_pos ⟨c, e⟩]; exact (cut_one hU near c (pm e) n).choose_spec.1
  clopen c e n := by rw [dif_pos ⟨c, e⟩]; exact (cut_one hU near c (pm e) n).choose_spec.2.1
  rest c e n := by rw [dif_pos ⟨c, e⟩]; exact (cut_one hU near c (pm e) n).choose_spec.2.2.2.1
  decides c e n := by rw [dif_pos ⟨c, e⟩]; exact (cut_one hU near c (pm e) n).choose_spec.2.2.2.2
end Make

/-- The clopen sets of a small enough space, in a row. -/
theorem clopen_row {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [Nonempty X]
    (h : IsTopologicalBasis {s : Set X | IsClopen s}) :
    ∃ U : ℕ → Set X, (∀ n, IsClopen (U n)) ∧ ∀ x, ∀ V ∈ 𝓝 x, ∃ n, x ∈ U n ∧ U n ⊆ V := by
  obtain ⟨B, hB, cB, bB⟩ := h.exists_countable
  have ne : B.Nonempty := let ⟨s, hs, _⟩ := bB.exists_subset_of_mem_open (mem_univ (Classical.arbitrary X)) isOpen_univ; ⟨s, hs⟩
  obtain ⟨U, rfl⟩ := cB.exists_eq_range ne
  refine ⟨U, fun n => hB ⟨n, rfl⟩, fun x V hV => ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, h⟩ := bB.mem_nhds_iff.1 hV
  exact ⟨n, h⟩

/-- Balls whose radius is no distance from the centre are clopen, and a countable space leaves plenty. -/
theorem countable_clopen {X : Type*} [MetricSpace X] [Countable X] : IsTopologicalBasis {s : Set X | IsClopen s} := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.isOpen) fun x V hx hV => ?_
  obtain ⟨ε, pos, sub⟩ := Metric.isOpen_iff.1 hV x hx
  obtain ⟨r, hr, r0, r1⟩ := ((countable_range (dist x)).dense_compl ℝ).exists_between pos
  have : Metric.ball x r = Metric.closedBall x r := by
    ext y; simp only [Metric.mem_ball, Metric.mem_closedBall]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h fun e => hr ⟨y, by rw [dist_comm]; exact e⟩⟩
  exact ⟨_, ⟨this ▸ Metric.isClosed_closedBall, Metric.isOpen_ball⟩, Metric.mem_ball_self r0, (Metric.ball_subset_ball r1.le).trans sub⟩

theorem tail {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [Countable X] [PerfectSpace X] [Nonempty X] :
    Nonempty (X ≃ₜ Cut.Tail) := by
  letI := metrizableSpaceMetric X
  haveI : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  obtain ⟨U, hU, near⟩ := clopen_row (countable_clopen (X := X))
  obtain ⟨e, inj⟩ := exists_injective_nat X
  classical
  have ex : ∀ C : Set X, ∃ x, (C.Nonempty → x ∈ C) ∧ ∀ y ∈ C, e x ≤ e y := fun C => by
    by_cases h : C.Nonempty
    · obtain ⟨x, hx, m⟩ := (measure e).wf.has_min C h
      exact ⟨x, fun _ => hx, fun y hy => not_lt.1 (m y hy)⟩
    · exact ⟨Classical.arbitrary X, fun k => absurd k h, fun y hy => absurd ⟨y, hy⟩ h⟩
  choose pick h1 h2 using ex
  let K := Cut.make hU near pick fun {C} => h1 C
  exact ⟨K.embedding.toHomeomorph.trans (Homeomorph.setCongr (K.range_countable e inj h2))⟩

/-- **Sierpiński's theorem.** A countable metrizable space with no isolated points is the space of
rational numbers. -/
theorem rationals (X : Type*) [TopologicalSpace X] [MetrizableSpace X] [Countable X] [PerfectSpace X] [Nonempty X] :
    Nonempty (X ≃ₜ ℚ) := by
  haveI : PerfectSpace ℚ := perfectSpace_iff_forall_not_isolated.2 fun x => inferInstance
  obtain ⟨f⟩ := tail (X := X); obtain ⟨g⟩ := tail (X := ℚ)
  exact ⟨f.trans g.symm⟩

/-- **Brouwer's theorem.** A compact totally disconnected metrizable space with no isolated points is
the space of endless rows of yes and no. -/
theorem cantor (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [SecondCountableTopology X] [PerfectSpace X] [Nonempty X] : Nonempty (X ≃ₜ (ℕ → Bool)) := by
  obtain ⟨U, hU, near⟩ := clopen_row (X := X) isTopologicalBasis_isClopen
  classical
  let K := Cut.make hU near (fun C => if h : C.Nonempty then h.some else Classical.arbitrary X)
    (fun {C} h => by simp only [dif_pos h]; exact h.some_mem)
  exact ⟨K.embedding.toHomeomorph.trans ((Homeomorph.setCongr K.range_compact).trans (Homeomorph.Set.univ _))⟩

#print axioms rationals
#print axioms cantor
end Kamea.Spaces
