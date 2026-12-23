module

public import Mathlib.Tactic.DeriveEncodable
import all Mathlib.Tactic.DeriveEncodable
public import Mathlib.Data.Rat.Encodable

namespace MAIS.O4.V2.Exact

public inductive T (ι : Type) where
  | lit (r : ℚ)
  | var (i : ι)
  | add (p q : T ι)
  | mul (p q : T ι)
open Lean Elab Command in
run_cmd do
  unless ← Mathlib.Deriving.Encodable.mkEncodableInstance #[``T] do
    throwError "Official Encodable handler did not apply to the original T"

@[no_expose] public instance encodableT {ι : Type} [Encodable ι] : Encodable (T ι) := instEncodableT

end MAIS.O4.V2.Exact
