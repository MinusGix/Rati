/-!
Two obligations have the same conclusion, the same hypothesis counts
and identical measured residuals. Which implication has its premise
available decides whether simplification helps the fallback.
-/

namespace ContinuationPair

theorem mustRestore {p q r : Prop} (_h : r → p) (_k : q → Nonempty p) (hq : q) : Nonempty p := by
  fail_if_success first | rfl | ((try simp) <;> grind)
  first | rfl | (solve | simp) | grind

theorem mustRewrite {p q r : Prop} (_h : q → p) (_k : r → Nonempty p) (hq : q) : Nonempty p := by
  fail_if_success first | rfl | (solve | simp) | grind
  first | rfl | ((try simp) <;> grind)

end ContinuationPair
