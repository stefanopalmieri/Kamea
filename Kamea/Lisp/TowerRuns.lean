import Kamea.Lisp.Tower

/-! # The tower, run and not reasoned about
Lean's kernel calculates these. Kept apart from `Kamea/Lisp/Tower.lean` because they are slow. -/
namespace Kamea.Lisp

/-- `equal`, two interpreters up. -/
example : calc' 100 .nil (tower 2 (alike' true)) = some (.val (truth true)) := by kernel_rfl
/-- One interpreter up, on the system of seven abilities itself. -/
example : SelfDescription.System (lisp (Form ⊕ Bool)) (shown (tower 1 (alike' false)) .nil)
    (encR (.val (truth false))) := by
  have hc : closedAt 0 (alike' false) := by
    simp [alike', equal, equalSelf, equalBody, falseP, closedAt]
  exact (tower_on_the_base hc (.val (.atom (Sum.inr false))) 1).2 (equal_right (ab' true) (ab' false))
end Kamea.Lisp
