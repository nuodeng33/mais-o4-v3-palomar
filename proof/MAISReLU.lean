module

public import Mathlib.Data.Real.Basic

@[expose] public section

/-! # The real rectified linear unit -/

namespace MAIS

/-- The ReLU activation on the real line. -/
noncomputable def relu (x : ℝ) : ℝ := max 0 x

end MAIS
