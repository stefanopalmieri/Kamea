import Kamea.Lisp.Tower

/-! # The tower, run: a no, and an error -/
namespace Kamea.Lisp
/-- `equal` on two unlike things, two interpreters up. -/
example : calc' 100 .nil (tower 2 (alike' false)) = some (.val (truth false)) := by kernel_rfl
/-- An error, two interpreters up: `if` of a pair. -/
example : calc' 100 .nil (tower 2 (.ite (.quote (ab' true)) falseP falseP)) =
    some (.err (.notTruth (ab' true).toVal)) := by kernel_rfl
end Kamea.Lisp
