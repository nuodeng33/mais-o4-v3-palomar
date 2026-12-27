module
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Sign.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Basis.Cardinality
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic.DeriveEncodable
import all Mathlib.Tactic.DeriveEncodable
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
@[expose] public section
open MeasureTheory Set Filter
open scoped Classical Topology BigOperators
namespace MAIS
noncomputable section
noncomputable def relu (x : ℝ) : ℝ := max 0 x
def variance (s : ℝ) : ℝ := (1 - s) * (1 + 3 * s) / 12
end
end MAIS
namespace MAIS.SparseUniform
noncomputable section
def coordinateLaw (s : ℝ) : Measure ℝ := ENNReal.ofReal s • Measure.dirac 0 + ENNReal.ofReal (1 - s) • (volume.restrict (Icc 0 1))
def inputLaw (m : ℕ) (s : ℝ) : Measure (Fin m → ℝ) := Measure.pi fun _ => coordinateLaw s
end
end MAIS.SparseUniform
namespace MAIS.O4FirstCap
noncomputable section
open SparseUniform
noncomputable def tiedRisk {n m : ℕ} (S : ℝ) (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) : ℝ := ∑ i : Fin m, ∫ x, (x i - relu (b i + ∑ j, (W.transpose * W) i j * x j)) ^ 2 ∂inputLaw m S
def gramCap {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (c : ℝ) : Prop := ∀ i j, i ≠ j → |(W.transpose * W) i j| ≤ c * Real.sqrt ((W.transpose * W) i i) * Real.sqrt ((W.transpose * W) j j)
def attainableRisk (m n : ℕ) (S c : ℝ) : Set ℝ := {z | ∃ W : Matrix (Fin n) (Fin m) ℝ, ∃ b : Fin m → ℝ, gramCap W c ∧ z = tiedRisk S W b}
noncomputable def frontier (m n : ℕ) (S c : ℝ) : ℝ := sInf (attainableRisk m n S c)
end
end MAIS.O4FirstCap
namespace MAIS.O4.Rank
noncomputable section
open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}
abbrev X (m : ℕ) := Fin m → ℝ
abbrev Net (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ
def affineRow (g : X m) (d : ℝ) (x : X m) : ℝ := d + ∑ k, g k * x k
def err (g : X m) (d : ℝ) (j : Fin m) (x : X m) : ℝ := (x j - relu (affineRow g d x)) ^ 2
def row (S : ℝ) (W : Net n m) (b : X m) (j : Fin m) : ℝ := ∫ x, err ((W.transpose * W) j) (b j) j x ∂inputLaw m S
def optimum (S c : ℝ) (W : Net n m) (b : X m) : Prop := gramCap W c ∧ tiedRisk S W b = frontier m n S c
def remaining (W : Net n m) (i : Fin m) : Submodule ℝ (X n) := Submodule.span ℝ (W.col '' {j | j ≠ i})
def meeting (m n : ℕ) (S : ℝ) : Set ℝ := {d | d ∈ Icc (0 : ℝ) 1 ∧ frontier m n S d = frontier m n S 1}
def nullLine (W : Net n m) (z : X m) : Prop := W.mulVec z = 0 ∧ (∑ i, z i ^ 2) = 1 ∧ ∀ x : X m, W.mulVec x = 0 → ∃ a : ℝ, ∀ i, x i = a * z i
def supportSize (z : X m) : ℕ := (Finset.univ.filter fun i => z i ≠ 0).card
end
end MAIS.O4.Rank
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform
def P (q : ℝ) : ℝ → ℝ := frontier 3 2 (1-q)
abbrev small := 𝓝[>] (0:ℝ)
def Extension (f : ℝ → ℝ) : Prop := ∃ g : ℝ → ℝ, AnalyticAt ℝ g 1 ∧ f =ᶠ[𝓝[<] (1:ℝ)] g
def cx (q x : ℝ) := q*(x/2+1/3)+q^2*(x^4/24-x^3/6+x^2/4-x/6-5/24)
def hx (q x : ℝ) := x^2+q*(x^3/3-x^2+x+1/3)+q^2*(-x^4/12+x^2/2-2*x/3-1/4)
def dc (q x : ℝ) := q/2+q^2*(x^3/6-x^2/2+x/2-1/6)
def dh (q x : ℝ) := 2*x+q*(x^2-2*x+1)+q^2*(-x^3/3+x-2/3)
def stat (q x : ℝ) := 2*dc q x*hx q x-dh q x*cx q x
def root (q : ℝ) := if h : ∃ x : ℝ, 0 < x ∧ x < q^2 ∧ stat q x = 0 then Classical.choose h else 0
def A (q : ℝ) := cx q (root q)/hx q (root q)
def B (q : ℝ) := A q * root q
def J (a : ℝ) := (a+1)/(3*a^2)
def vg (a g b : ℝ) := (a-1)/2+b+2*g/3+J a*((b+g)^3/g-(b+g)^4/(4*g^2))
def dg (q a g b : ℝ) := q*(1-q)*b^3/(3*g^2)+q^2*vg a g b
def bb (q a g b : ℝ) := (1-q)^2+q*(1-q)*(1-b/g)+q^2*(1+3*J a*(b+g)^2/(2*g))
def cc (q a g b : ℝ) := -q*(1-q)/(3*g)+q^2*J a*(b+g)/g
def slope (q : ℝ) := dg q (A q) (-A q) (B q)
def curvature (q : ℝ) := bb q (A q) (-A q) (B q)
def skew (q : ℝ) := cc q (A q) (-A q) (B q)
def sigma (q : ℝ) := q/3-q^2/4
def kappa (q : ℝ) := q/4-q^2/2+q^3/4
def mean (q : ℝ) (f : ℝ → ℝ → ℝ) := ∫ x, ∫ y, f x y ∂coordinateLaw (1-q) ∂coordinateLaw (1-q)
def pos2 (q g t b : ℝ) := mean q fun x y => relu (g*y+(t*x+b))^2
def neg3 (q g t b : ℝ) := mean q fun x y => min (g*y+(t*x+b)) 0 ^ 3
def lag (q b : ℝ) := mean q fun x y => relu (b-x-y)
def equation (q b : ℝ) := 2*(1-q)*lag q b+q/2*(b-q)
def offset (q : ℝ) := if h : ∃ b, 0 < b ∧ b < q ∧ equation q b = 0 then Classical.choose h else 0
def height (q : ℝ) := 3*(q-offset q)/2
def tailLoss (q : ℝ) := (1-q)*pos2 q (-1) (-1) (offset q)+q/4*(offset q-q)^2
def iso (q : ℝ) := sigma q * (curvature q+q)
def rate (q : ℝ) := 4*slope q+2*iso q+tailLoss q
def thirdTerm (q g t u b : ℝ) := -slope q*u*(g+t)^2+skew q*kappa q*(g^3+t^3)+(2*q/3)*neg3 q g t b
def rho (q : ℝ) := Real.sqrt (A q/2)
def alpha (q : ℝ) := rate q*(A q/2)
def beta (q : ℝ) := rho q ^ 3 * (thirdTerm q (-1) (-1) (height q) (offset q)+rate q*height q)
def Partition (f : ℝ → ℝ) : Prop := ∃ n : ℕ, 0 < n ∧ ∃ a : Fin (n+1) → ℝ, StrictMono a ∧ a 0 = 0 ∧ a (Fin.last n) = 1 ∧ ∀ i : Fin n, ∃ g : ℝ → ℝ, AnalyticAt ℝ g (a i.succ) ∧ EqOn f g (Ioo (a i.castSucc) (a i.succ))
end
end MAIS.O4.Endpoint
namespace MAIS.O4.Rank
noncomputable section
open SparseUniform O4FirstCap
variable {n m : ℕ}
def score (W : Net n m) (b : X m) (i : Fin m) : X m → ℝ := affineRow ((W.transpose * W) i) (b i)
def active (z x : ℝ) : ℝ := if 0 < z then z - x else 0
def residue (W : Net n m) (b : X m) (i : Fin m) (x : X m) := active (score W b i x) (x i)
def stress (S : ℝ) (W : Net n m) (b : X m) : Net m m := fun i j => ∫ x, residue W b i x * x j ∂inputLaw m S
end
end MAIS.O4.Rank
namespace MAIS.O4.Select
noncomputable section
open O4FirstCap Rank Set MeasureTheory SparseUniform
variable {m n : ℕ} {s z c : ℝ}
def stressEq (S : ℝ) (W : Net n m) (b : X m) : Prop := W * (stress S W b + (stress S W b).transpose) = 0 ∧ ∀ j, (∫ x, residue W b j x ∂inputLaw m S) = 0
abbrev V (n m : ℕ) := (Fin n × Fin m) ⊕ Fin m
def matrix (v : V n m → ℝ) : Net n m := fun i j => v (.inl (i,j))
def bias (v : V n m → ℝ) : X m := fun j => v (.inr j)
def cost (s : ℝ) (v : V n m → ℝ) := tiedRisk s (matrix v) (bias v)
def projection (n m : ℕ) (s z : ℝ) : Set ℝ := {h | h ∈ Icc (0:ℝ) 1 ∧ ∃ W : Net n m, ∃ b : X m, stressEq s W b ∧ tiedRisk s W b = z ∧ ∀ i j, i ≠ j → ((W.transpose * W) i j)^2 ≤ h * (W.transpose * W) i i * (W.transpose * W) j j}
end
end MAIS.O4.Select
namespace MAIS.PolynomialBranches
noncomputable section
open SignType
inductive SignTree (ι : Type*) (α : Type*)
  | leaf (value : α)
  | test (polynomial : MvPolynomial ι ℚ) (next : SignType → SignTree ι α)
namespace SignTree
def run {ι α : Type*} (x : ι → ℝ) : SignTree ι α → α
  | .leaf a => a
  | .test p next => run x (next (sign ((@MvPolynomial.aeval ℚ ℝ ι Rat.commSemiring Real.instCommSemiring
    (@DivisionRing.toRatAlgebra ℝ Real.instDivisionRing
      (@IsStrictOrderedRing.toCharZero ℝ
        (@Ring.toSemiring ℝ (@DivisionRing.toRing ℝ Real.instDivisionRing))
        Real.partialOrder Real.instIsStrictOrderedRing)) x) p)))
end SignTree
inductive Expr (ι : Type*)
  | polynomial (p : MvPolynomial ι ℚ)
  | add (a b : Expr ι)
  | neg (a : Expr ι)
  | mul (a b : Expr ι)
  | inv (a : Expr ι)
namespace Expr
def eval {ι : Type*} (x : ι → ℝ) : Expr ι → ℝ
  | .polynomial p => (@MvPolynomial.aeval ℚ ℝ ι Rat.commSemiring Real.instCommSemiring
    (@DivisionRing.toRatAlgebra ℝ Real.instDivisionRing
      (@IsStrictOrderedRing.toCharZero ℝ
        (@Ring.toSemiring ℝ (@DivisionRing.toRing ℝ Real.instDivisionRing))
        Real.partialOrder Real.instIsStrictOrderedRing)) x) p
  | .add a b => eval x a + eval x b
  | .neg a => -eval x a
  | .mul a b => eval x a * eval x b
  | .inv a => (eval x a)⁻¹
end Expr
end
end MAIS.PolynomialBranches
namespace MAIS.ParametricPolynomials
noncomputable section
open Polynomial MAIS.PolynomialBranches
open scoped Polynomial
abbrev Coefficients (ι : Type*) := List (Expr ι)
def specialize {ι : Type*} (x : ι → ℝ) : Coefficients ι → ℝ[X]
  | [] => 0
  | h :: t => C (h.eval x) + X * specialize x t
end
end MAIS.ParametricPolynomials
namespace MAIS.RealQuantifierElimination
noncomputable section
open SignType Polynomial MAIS.PolynomialBranches MAIS.ParametricPolynomials
open scoped Polynomial
def tests {ι : Type*} : SignTree ι Bool → List (MvPolynomial ι ℚ)
  | .leaf _ => []
  | .test p next => p :: (tests (next (-1)) ++ tests (next 0) ++ tests (next 1))
def splitPolynomial {ι : Type*} (p : MvPolynomial (Option ι) ℚ) : Coefficients ι := let q := MvPolynomial.optionEquivLeft ℚ ι p
  List.ofFn fun i : Fin (q.natDegree + 1) => Expr.polynomial (q.coeff i.val)
def testRoots {ι : Type*} (t : SignTree (Option ι) Bool) (x : ι → ℝ) : Finset ℝ := by
  classical
  exact (tests t).toFinset.biUnion fun p => (specialize x (splitPolynomial p)).roots.toFinset
end
end MAIS.RealQuantifierElimination
namespace MAIS.O4.V2
noncomputable section
open Polynomial MAIS.PolynomialBranches MAIS.RealQuantifierElimination O4FirstCap Rank Set Select
variable {ι : Type} {n m : ℕ}
abbrev Inputs := Option Bool
abbrev Table := SignTree Inputs Bool
def pair (q z : ℝ) : Bool → ℝ := fun i => if i then z else q
def input (q h y : ℝ) : Inputs → ℝ := fun i => Option.elim i y (pair q h)
def Correct (n m : ℕ) (t : Table) : Prop :=
  ∀ ⦃q h y : ℝ⦄, 0 < q → q < 1 → h ∈ Icc (0:ℝ) 1 →
    (t.run (input q h y) = true ↔ frontier m n (1-q) (Real.sqrt h) ≤ y)
def grid (t : SignTree (Option ι) Bool) (x : ι → ℝ) (l u : ℝ) : Finset ℝ := insert l (insert u ((testRoots t x).filter (fun z => z ∈ Icc l u)))
def accepted (t : SignTree (Option ι) Bool) (x : ι → ℝ) (l u : ℝ) : Finset ℝ := (grid t x l u).filter (fun z => t.run (fun i => Option.elim i z x) = true)
def swap : Inputs → Inputs
  | none => some true
  | some true => none
  | some false => some false
def other : Table → Table
  | .leaf b => .leaf b
  | .test p next => .test (MvPolynomial.rename swap p) (fun s => other (next s))
def losses (t : Table) (n m : ℕ) (q c : ℝ) : Finset ℝ := accepted t (pair q (c^2)) 0 (((m-n : ℕ) : ℝ) * variance (1-q))
def squares (t : Table) (q y : ℝ) : Finset ℝ := accepted (other t) (pair q y) 0 1
end
end MAIS.O4.V2
namespace MAIS.O4.V2.Exact
open Filter Set Polynomial SignType O4FirstCap Rank
public inductive T (ι : Type) where
  | lit (r : ℚ)
  | var (i : ι)
  | add (p q : T ι)
  | mul (p q : T ι)
namespace StableEncoding
inductive Tree : Type where
  | nat (n : ℕ)
  | cons (a b : Tree)
def Tree.encode : Tree → ℕ
  | .nat n => Nat.pair 0 n
  | .cons a b => Nat.pair (a.encode + 1) b.encode
theorem nat_unpair_lt_2 {n : ℕ} (h : (Nat.unpair n).1 ≠ 0) : (Nat.unpair n).2 < n :=
  (Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero h)).trans_le (Nat.unpair_add_le n)
def Tree.decode (n : ℕ) : Tree :=
  if h : (Nat.unpair n).1 = 0 then .nat (Nat.unpair n).2 else
    .cons (Tree.decode ((Nat.unpair n).1 - 1)) (Tree.decode (Nat.unpair n).2)
termination_by n
decreasing_by
  · exact (Nat.pred_lt h).trans_le (Nat.unpair_left_le n)
  · exact nat_unpair_lt_2 h
theorem Tree.decode_encode (t : Tree) : decode (encode t) = t := by
  induction t with
  | nat n => change decode (Nat.pair 0 n) = .nat n; rw [Tree.decode, Nat.unpair_pair]; rfl
  | cons a b iha ihb =>
    change decode (Nat.pair (a.encode+1) b.encode) = .cons a b
    rw [Tree.decode, Nat.unpair_pair, dif_neg (Nat.succ_ne_zero a.encode)]
    rw [Nat.add_sub_cancel, iha, ihb]
instance treeEncodable : Encodable Tree := ⟨Tree.encode, some ∘ Tree.decode, fun t => congrArg some (Tree.decode_encode t)⟩
def toT {ι : Type} [Encodable ι] : T ι → Tree
  | .lit r => .cons (.nat 0) (.cons (.nat (Encodable.encode r)) (.nat 0))
  | .var i => .cons (.nat 1) (.cons (.nat (Encodable.encode i)) (.nat 0))
  | .add p q => .cons (.nat 2) (.cons (toT p) (.cons (toT q) (.nat 0)))
  | .mul p q => .cons (.nat 3) (.cons (toT p) (.cons (toT q) (.nat 0)))
def fromT {ι : Type} [Encodable ι] : Tree → Option (T ι)
  | .cons (.nat 0) (.cons (.nat r) (.nat 0)) => match Encodable.decode r with | some r => some (.lit r) | _ => none
  | .cons (.nat 1) (.cons (.nat i) (.nat 0)) => match Encodable.decode i with | some i => some (.var i) | _ => none
  | .cons (.nat 2) (.cons p (.cons q (.nat 0))) => match fromT p,fromT q with | some p,some q => some (.add p q) | _,_ => none
  | .cons (.nat 3) (.cons p (.cons q (.nat 0))) => match fromT p,fromT q with | some p,some q => some (.mul p q) | _,_ => none
  | _ => none
theorem from_toT {ι : Type} [Encodable ι] (x : T ι) : fromT (toT x) = some x := by
  induction x <;> simp [toT, fromT, *]
@[instance_reducible] def explicitT {ι : Type} [Encodable ι] : Encodable (T ι) := Encodable.ofLeftInjection toT fromT from_toT
end StableEncoding
@[no_expose] public instance encodableT {ι : Type} [Encodable ι] : Encodable (T ι) := StableEncoding.explicitT
abbrev U := T Unit
namespace T
variable {ι κ : Type}
def sub (v : ι → T κ) : T ι → T κ
  | .lit q => .lit q
  | .var i => v i
  | .add p q => .add (p.sub v) (q.sub v)
  | .mul p q => .mul (p.sub v) (q.sub v)
noncomputable def val (x : ι → ℝ) : T ι → ℝ
  | .lit q => q
  | .var i => x i
  | .add p q => p.val x + q.val x
  | .mul p q => p.val x * q.val x
def rat (x : ℚ) : U → ℚ
  | .lit q => q
  | .var _ => x
  | .add p q => p.rat x + q.rat x
  | .mul p q => p.rat x * q.rat x
def deg : U → ℕ
  | .lit _ => 0
  | .var _ => 1
  | .add p q => max p.deg q.deg
  | .mul p q => p.deg + q.deg
noncomputable def real (p : U) (x : ℝ) := p.val (fun _ => x)
def equal (p q : U) : Bool := decide (∀ i : Fin (max p.deg q.deg + 1), p.rat i.val = q.rat i.val)
def err (l u : ℚ) : U → ℚ
  | .lit _ => 0
  | .var _ => u-l
  | .add p q => p.err l u + q.err l u
  | .mul p q => p.err l u * q.err l u + p.err l u * |q.rat l| + |p.rat l| * q.err l u
def positive (p : U) (l u : ℚ) : Bool := decide (p.err l u < p.rat l)
end T
inductive Gate (ι : Type) where
  | lit (b : Bool)
  | pos (p : T ι)
  | zero (p : T ι)
  | both (g h : Gate ι)
  | alt (g h : Gate ι)
namespace Gate
variable {ι κ : Type}
def sub (v : ι → T κ) : Gate ι → Gate κ
  | .lit b => .lit b
  | .pos p => .pos (p.sub v)
  | .zero p => .zero (p.sub v)
  | .both g h => .both (g.sub v) (h.sub v)
  | .alt g h => .alt (g.sub v) (h.sub v)
def Holds (x : ι → ℝ) : Gate ι → Prop
  | .lit b => b = true
  | .pos p => 0 < p.val x
  | .zero p => p.val x = 0
  | .both g h => g.Holds x ∧ h.Holds x
  | .alt g h => g.Holds x ∨ h.Holds x
def check (P : U) (pool : List U) (l u : ℚ) : Gate Unit → Bool
  | .lit b => b
  | .pos p => p.positive l u
  | .zero p => pool.any fun w => p.equal (.mul P w)
  | .both g h => g.check P pool l u && h.check P pool l u
  | .alt g h => g.check P pool l u || h.check P pool l u
end Gate
def bracket (P : U) (l u : ℚ) := decide (l < u ∧ P.rat l * P.rat u < 0)
structure Name where
  p : U
  l : ℚ
  u : ℚ
def Name.rep (N : Name) (x : ℝ) := ∀ z : ℝ,
  (N.p.real z = 0 ∧ (N.l : ℝ) < z ∧ z < (N.u : ℝ)) ↔ z = x
def Name.test (N : Name) (i : Inputs) : Gate Inputs :=
  .both (.zero (N.p.sub fun _ => .var i))
    (.both (.pos (.add (.var i) (.lit (-N.l)))) (.pos (.add (.lit N.u) (.mul (.lit (-1)) (.var i)))))
structure Cert where
  P : U
  l : ℚ
  u : ℚ
  q : U
  c : U
  z : U
  pool : List U
namespace StableEncoding
def toCert (w : Cert) : Tree :=
  letI : Encodable U := explicitT
  .cons (.nat 0) (.cons (.nat (Encodable.encode w.P)) (.cons (.nat (Encodable.encode w.l)) (.cons (.nat (Encodable.encode w.u)) (.cons (.nat (Encodable.encode w.q)) (.cons (.nat (Encodable.encode w.c)) (.cons (.nat (Encodable.encode w.z)) (.cons (.nat (Encodable.encode w.pool)) (.nat 0))))))))
def fromCertFields (p l u q c z pool : ℕ) : Option Cert := do
  letI : Encodable U := explicitT
  return ⟨← Encodable.decode p, ← Encodable.decode l, ← Encodable.decode u, ← Encodable.decode q, ← Encodable.decode c, ← Encodable.decode z, ← Encodable.decode pool⟩
def fromCert : Tree → Option Cert
  | .cons (.nat 0) (.cons (.nat p) (.cons (.nat l) (.cons (.nat u) (.cons (.nat q) (.cons (.nat c) (.cons (.nat z) (.cons (.nat pool) (.nat 0)))))))) => fromCertFields p l u q c z pool
  | _ => none
theorem from_toCert (w : Cert) : fromCert (toCert w) = some w := by
  letI : Encodable U := explicitT
  rcases w with ⟨p,l,u,q,c,z,pool⟩
  change fromCertFields (Encodable.encode p) (Encodable.encode l) (Encodable.encode u) (Encodable.encode q) (Encodable.encode c) (Encodable.encode z) (Encodable.encode pool) = some ⟨p,l,u,q,c,z,pool⟩
  simp only [fromCertFields, Encodable.encodek]; rfl
@[instance_reducible] def explicitCert : Encodable Cert := Encodable.ofLeftInjection toCert fromCert from_toCert
end StableEncoding
@[no_expose] instance encodableCert : Encodable Cert := StableEncoding.explicitCert
def Cert.v (w : Cert) : Inputs → U
  | some false => w.q
  | some true => w.c
  | none => w.z
def Cert.denotes (w : Cert) (z : ℝ) : Prop :=
  (∃ t ∈ Icc (w.l:ℝ) (w.u:ℝ), w.P.real t = 0) ∧
  ∀ t ∈ Icc (w.l:ℝ) (w.u:ℝ), w.P.real t = 0 → w.z.real t = z
def Cert.check (g : Gate Inputs) (w : Cert) : Bool := bracket w.P w.l w.u && (g.sub w.v).check w.P w.pool w.l w.u
def attempt (g : Gate Inputs) (k : ℕ) : Option Cert := (Encodable.decode k).filter (Cert.check g)
def search (g : Gate Inputs) : ℕ → Option Cert
  | 0 => none
  | k+1 => (search g k).or (attempt g k)
def query (g : Gate Inputs) (Q C : Name) : Gate Inputs := .both (Q.test (some false)) (.both (C.test (some true)) g)
def run (g : Gate Inputs) (Q C : Name) (k : ℕ) := search (query g Q C) k
def Computes (g : Gate Inputs) (Q C : Name) (z : ℝ) : Prop :=
  (∃ N : ℕ, ∀ k ≥ N, ∃ w, run g Q C k = some w) ∧
  (∀ k w, run g Q C k = some w → w.denotes z)
end MAIS.O4.V2.Exact
namespace MAIS.O4.Rank
noncomputable section
open SparseUniform O4FirstCap
variable {n m : ℕ}
abbrev Params (n m : ℕ) := (Fin n → X m) × X m
def objective (S : ℝ) (p : Params n m) : ℝ := tiedRisk S (n := n) p.1 p.2
end
end MAIS.O4.Rank
namespace MAIS.O4.V2
noncomputable section
open Rank O4FirstCap
variable {n m : ℕ}
def radius (q : ℝ) (W : Net n m) (b : X m) : ℝ :=
  1 + 16*m / (Nat.cast (R := ℝ) (3 : ℕ)) + (m:ℝ)*(1+16*m / (Nat.cast (R := ℝ) (3 : ℕ)))^2 -
    q^2 * ((∑ i, ∑ r, (W r i)^2) + ∑ i, (b i)^2)
end
end MAIS.O4.V2
namespace MAIS.O4.V2.Physical
noncomputable section
open Rank O4FirstCap
variable {n m : ℕ}
abbrev Pair (m : ℕ) := Fin m × Fin m
abbrev Edge (m : ℕ) := {z : Pair m // z.1 < z.2}
def tri (m : ℕ) : Finset (Pair m) := Finset.univ.filter (fun z => z.1 ≤ z.2)
def T (m : ℕ) := m*(m+3)
def R (q : ℝ) (p : Params n m) : ℝ := radius q (Matrix.of p.1) p.2
def G (p : Params n m) (i j : Fin m) : ℝ := (Matrix.transpose p.1 * Matrix.of p.1) i j
def D (p : Params n m) : ℝ := (∏ z ∈ tri m, G p z.1 z.2) * ∏ i, G p i i
def J (p : Params n m) : ℝ := (∑ i, ∑ r, (p.1 r i)^(T m+8)) + ∑ i, (p.2 i)^(T m+8)
def F (h : ℝ) (z : Edge m) (p : Params n m) : ℝ := h * G p z.val.1 z.val.1 * G p z.val.2 z.val.2 - (G p z.val.1 z.val.2)^2
end
end MAIS.O4.V2.Physical
namespace MAIS.O4.V2.QR
noncomputable section
open Rank O4FirstCap
variable {n m : ℕ}
abbrev Free (n m : ℕ) := {z : Fin n × Fin m // z.1.val ≤ z.2.val}
abbrev Coord (n m : ℕ) := Free n m ⊕ Fin m
def ofChart (x : Coord n m → ℝ) : Params n m :=
  (fun i j => if h : i.val ≤ j.val then x (.inl ⟨(i,j),h⟩) else 0,
   fun i => x (.inr i))
end
end MAIS.O4.V2.QR
namespace MAIS.O4.V2.Witness
noncomputable section
variable {E I : Type} [TopologicalSpace E] [Fintype I]
variable (R D L J : E → ℝ) (f : I → E → ℝ) (y : ℝ) (t : ℕ)
def sign (s : Bool) : ℝ := if s then 1 else -1
def penalty (f : I → E → ℝ) (δ : ℝ) (x : E) : ℝ := ∑ i, (min 0 (f i x + δ))^2
def score (s : Bool) (δ : ℝ) (x : E) : ℝ := δ * (sign s * D x) * R x * (y+δ-L x) - penalty f δ x - δ^(2*t+3)*J x
def M (δ : ℝ) : Prop := ∃ (s : Bool) (x : E), 0 < R x ∧ 0 < sign s * D x ∧
    0 < score R D L J f y t s δ x ∧ IsLocalMax (score R D L J f y t s δ) x
end
end MAIS.O4.V2.Witness
namespace MAIS.O4.V2.Recover
noncomputable section
open Physical QR Rank O4FirstCap MAIS.PolynomialBranches
section
variable {ι : Type} {d n m : ℕ} {q h y : ℝ}
def fixes (e : ι ≃ Fin d) (k : ℕ) (x z : ι → ℝ) := ∀ j, (e j).val < k → z j = x j
abbrev V (n m : ℕ) := Coord n m → ℝ
def bulk (q : ℝ) (x : V n m) := 1 + R q (ofChart x)
def physical (n m : ℕ) (q h y : ℝ) : Set (V n m) :=
  {x | 0 ≤ R q (ofChart x)} ∩ {x | ∀ z, 0 ≤ F h z (ofChart x)} ∩
    {x | objective (1-q) (ofChart x) ≤ y}
abbrev Idx (n m : ℕ) := Edge m ⊕ (Unit ⊕ (Coord n m × Bool ⊕ Unit))
def residual (q h : ℝ) (e : Coord n m ≃ Fin d) (i : Coord n m) (x : V n m) (a : ℝ) :
    Idx n m → V n m → ℝ
  | .inl z, w => F h z (ofChart w)
  | .inr (.inl _), w => R q (ofChart w)
  | .inr (.inr (.inl (j,s))), w =>
      if (e j).val < (e i).val then Witness.sign s * (x j-w j) else 0
  | .inr (.inr (.inr _)), w => a - w i
def bound (e : Coord n m ≃ Fin d) (i : Coord n m) (x : V n m) (q h y a : ℝ) := ∃ w ∈ physical n m q h y, fixes e (e i).val x w ∧ w i ≤ a
def strict (e : Coord n m ≃ Fin d) (i : Coord n m) (x : V n m) (q h y a δ : ℝ) :=
  Witness.M (bulk q) (D ∘ ofChart) (objective (1-q) ∘ ofChart)
    (J ∘ ofChart) (residual q h e i x a) y (T m) δ
variable (e : Coord n m ≃ Fin d)
end
variable {n m d : ℕ} {q h y : ℝ}
variable (e : Coord n m ≃ Fin d)
abbrev Info (n m : ℕ) := Coord n m ⊕ Inputs
section
variable (i : Coord n m)
def prefixData (x : V n m) (q h y : ℝ) : Info n m → ℝ := Sum.elim (fun j => if (e j).val < (e i).val then x j else 0) (input q h y)
end
def M (m : ℕ) (q : ℝ) := Real.sqrt ((1+16*(m:ℝ)/3 + (m:ℝ)*(1+16*m/3)^2)/q^2)
end
end MAIS.O4.V2.Recover
section
open scoped BigOperators Classical
open MvPolynomial
namespace MAIS.O4.V2.Diamond
noncomputable section
variable {ι : Type} {a : ℕ}
abbrev Exps (ι : Type) := ι →₀ ℕ
abbrev Poly (ι : Type) := MvPolynomial ι ℝ
@[reducible] def coeff (u : Exps ι) (p : Poly ι) : ℝ := p.coeff u
def head (a : ℕ) (i : ι) : Exps ι := Finsupp.single i a
def Small (a : ℕ) (v : Exps ι) := ∀ i, v i < a
variable (p : ι → Poly ι) (hd : ∀ i, (p i).totalDegree < a)
theorem split {v : Exps ι} (h : ¬ Small a v) : ∃ i, head a i ≤ v :=
  (Classical.not_forall.mp (show ¬ ∀ i, v i < a from h)).elim fun i hi => ⟨i,Finsupp.single_le_iff.mpr (not_lt.mp hi)⟩
def wt (x : Exps ι) := x.sum (fun _ n => n)
theorem wt_add (u v : Exps ι) : wt (u+v) = wt u + wt v := Finsupp.sum_add_index' (h := fun _ ↦ id) (congrFun rfl) fun _ _ ↦ congrFun rfl
theorem wt_head (a : ℕ) (i : ι) : wt (head a i) = a := Finsupp.sum_single_index (h := fun _ => id) rfl
include hd in
theorem smaller (i : ι) (u : Exps ι) (v : Exps ι) (hv : v ∈ (p i).support) :
    wt (u+v) < wt (u+head a i) := by
  rw [wt_add,wt_add,wt_head]
  exact Nat.add_lt_add_left (lt_of_le_of_lt (le_totalDegree hv) (hd i)) _
def nf (p : ι → Poly ι) (hd : ∀ i, (p i).totalDegree < a) (v : Exps ι) : Poly ι :=
  if h : Small a v then monomial v 1 else
    let i := (split h).choose
    let u := v - head a i
    ∑ w ∈ (p i).support.attach, (coeff w.val (p i)) • nf p hd (u + w.val)
termination_by wt v
decreasing_by
  have he : u + head a i = v := tsub_add_cancel_of_le (split h).choose_spec
  exact (smaller p hd i u w.val w.prop).trans_eq (congrArg wt he)
def step (i : ι) (u : Exps ι) : Poly ι := ∑ w ∈ (p i).support, (coeff w (p i)) • nf p hd (u+w)
theorem chosen (v : Exps ι) (h : ¬ Small a v) :
    nf p hd v = step p hd (split h).choose (v - head a (split h).choose) := by
  rw [nf,dif_neg h,step]
  let i := (split h).choose
  exact Finset.sum_attach (p i).support (fun w => coeff w (p i) • nf p hd (v - head a i + w))
theorem step_pair (u : Exps ι) (i j : ι)
    (hi : ∀ w ∈ (p i).support, nf p hd (u+w+head a j) = step p hd j (u+w))
    (hj : ∀ w ∈ (p j).support, nf p hd (u+w+head a i) = step p hd i (u+w)) :
    step p hd i (u + head a j) = step p hd j (u + head a i) := by
  have aux (k l : ι)
      (h : ∀ w ∈ (p k).support, nf p hd (u+w+head a l) = step p hd l (u+w)) :
      step p hd k (u+head a l) =
        ∑ w ∈ (p k).support, coeff w (p k) • step p hd l (u+w) := by
    unfold step
    apply Finset.sum_congr rfl
    intro w hw
    rw [add_right_comm u (head a l) w,h _ hw]
    rfl
  rw [aux i j hi,aux j i hj]
  simp only [step,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro v _
  rw [add_right_comm u v w,smul_comm]
theorem normal (u : Exps ι) (i : ι) :
    nf p hd (u+head a i) = step p hd i u := by
  suffices hh : ∀ v : Exps ι, ∀ j : ι, ∀ r, v = r + head a j → nf p hd v = step p hd j r from
    hh _ i u rfl
  intro v
  induction v using (measure (fun v : Exps ι => wt v)).wf.induction with
  | h v ih =>
    intro j r he
    have hn : ¬ Small a v := by
      intro ha
      have hh := ha j
      rw [he,Finsupp.add_apply,head,Finsupp.single_eq_same] at hh
      exact (not_lt_of_ge (Nat.le_add_left a (r j))) hh
    let k := (split hn).choose
    have hk : head a k ≤ v := (split hn).choose_spec
    rw [chosen p hd v hn]
    change step p hd k (v-head a k) = _
    by_cases hkj : k = j
    · rw [hkj,he,add_tsub_cancel_right]
    have hkr : head a k ≤ r := by
      rw [he] at hk
      rw [head,Finsupp.single_le_iff] at hk ⊢
      simpa [head,hkj,Ne.symm hkj] using hk
    let s := r - head a k
    have hr : s + head a k = r := tsub_add_cancel_of_le hkr
    have hv : v = s + head a j + head a k := by rw [add_right_comm,hr,he]
    have hw : v-head a k = s + head a j := by rw [hv,add_tsub_cancel_right]
    rw [hw,← hr]
    apply step_pair
    · intro w hw
      apply ih _ _ j (s+w) rfl
      change wt (s+w+head a j) < wt v
      rw [add_right_comm,hv]
      exact smaller p hd k _ w hw
    · intro w hw
      apply ih _ _ k (s+w) rfl
      change wt (s+w+head a k) < wt v
      rw [add_right_comm,hr,he]
      exact smaller p hd j _ w hw
end
end MAIS.O4.V2.Diamond
open scoped BigOperators Classical
open MvPolynomial Module
namespace MAIS.O4.V2.Diamond
noncomputable section
variable {ι : Type} {a : ℕ}
variable (p : ι → Poly ι) (hd : ∀ i, (p i).totalDegree < a)
def reduction : Poly ι →ₗ[ℝ] Poly ι := (basisMonomials ι ℝ).constr ℝ (nf p hd)
theorem red_one (u : Exps ι) : reduction p hd (monomial u 1) = nf p hd u := by
  simpa [reduction,coe_basisMonomials] using (basisMonomials ι ℝ).constr_basis ℝ (nf p hd) u
theorem red_mon (u : Exps ι) (r : ℝ) :
    reduction p hd (monomial u r) = r • nf p hd u := by
  rw [← red_one,← map_smul,smul_monomial,smul_eq_mul,mul_one]
def equations (a : ℕ) (p : ι → Poly ι) (i : ι) : Poly ι := X i ^ a - p i
def relations (a : ℕ) (p : ι → Poly ι) := Ideal.span (Set.range (equations a p))
theorem reduce_generator (u : Exps ι) (i : ι) :
    reduction p hd (monomial u 1 * equations a p i) = 0 := by
  rw [equations,mul_sub,map_sub,sub_eq_zero,X_pow_eq_monomial,monomial_mul,mul_one,red_one]
  rw [show Finsupp.single i a = head a i by rfl,normal,step]
  conv_rhs => rw [(p i).as_sum,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [monomial_mul,one_mul,red_mon]
theorem reduce_multiple (r : Poly ι) (i : ι) :
    reduction p hd (r * equations a p i) = 0 := by
  rw [r.as_sum,Finset.sum_mul,map_sum]
  apply Finset.sum_eq_zero
  intro u _
  rw [show monomial u (coeff u r) = (coeff u r) • (monomial u (1:ℝ)) by
    rw [smul_monomial,smul_eq_mul,mul_one],smul_mul_assoc,map_smul,reduce_generator,smul_zero]
theorem kills {r : Poly ι} (hr : r ∈ relations a p) : reduction p hd r = 0 := by
  have h : ∀ w : Poly ι, reduction p hd (w*r) = 0 := by
    change r ∈ Submodule.span (Poly ι) (Set.range (equations a p)) at hr
    refine Submodule.span_induction (p := fun x _ => ∀ w : Poly ι, reduction p hd (w*x) = 0)
      ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨i,rfl⟩ w
      exact reduce_multiple p hd w i
    · simp
    · intro x y _ _ hx hy w
      rw [mul_add,map_add,hx,hy,zero_add]
    · intro c x _ hx w
      rw [smul_eq_mul,← mul_assoc,hx]
  simpa using h 1
abbrev Box (ι : Type) (a : ℕ) := {u : Exps ι // Small a u}
def classes (a : ℕ) (p : ι → Poly ι) (u : Box ι a) : Poly ι ⧸ relations a p := Ideal.Quotient.mk (relations a p) (monomial u.val 1)
include hd in
theorem independent : LinearIndependent ℝ (classes a p) := by
  let I := relations a p
  have h : I.restrictScalars ℝ ≤ LinearMap.ker (reduction p hd) := fun _ hx => kills p hd hx
  let f : (Poly ι ⧸ I) →ₗ[ℝ] Poly ι := (I.restrictScalars ℝ).liftQ (reduction p hd) h
  apply LinearIndependent.of_comp f
  have he : f ∘ classes a p = (basisMonomials ι ℝ) ∘ (Subtype.val : Box ι a → Exps ι) := by
    funext u
    change reduction p hd (monomial u.val 1) = (basisMonomials ι ℝ) u.val
    rw [red_one,nf,dif_pos u.prop,coe_basisMonomials]
  rw [he]
  exact (basisMonomials ι ℝ).linearIndependent.comp _ Subtype.val_injective
include hd in
theorem spanning (u : Exps ι) :
    Ideal.Quotient.mk (relations a p) (monomial u 1) ∈
      Submodule.span ℝ (Set.range (classes a p)) := by
  let I := relations a p
  let G := Submodule.span ℝ (Set.range (classes a p))
  let f := Ideal.Quotient.mkₐ ℝ I
  change f (monomial u 1) ∈ G
  induction u using (measure (fun v : Exps ι => wt v)).wf.induction with
  | h u ih =>
    by_cases hu : Small a u
    · exact Submodule.subset_span (Set.mem_range_self (f:=classes a p) ⟨u,hu⟩)
    obtain ⟨i,hi⟩ := split hu
    let s := u - head a i
    have he : s + head a i = u := tsub_add_cancel_of_le hi
    have hg : f (monomial (head a i) 1) = f (p i) := by
      rw [← sub_eq_zero,← map_sub]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hh : equations a p i ∈ I := Ideal.subset_span (Set.mem_range_self (f:=equations a p) i)
      rw [equations,X_pow_eq_monomial] at hh
      exact hh
    rw [← he,show monomial (s+head a i) (1:ℝ) = monomial s 1 * monomial (head a i) 1 by
      rw [monomial_mul,mul_one],map_mul,hg,← map_mul,(p i).as_sum,Finset.mul_sum,map_sum]
    apply Submodule.sum_mem
    intro v hv
    rw [monomial_mul,one_mul,show monomial (s+v) (coeff v (p i)) =
        coeff v (p i) • (monomial (s+v) (1:ℝ)) by rw [smul_monomial,smul_eq_mul,mul_one],map_smul]
    apply G.smul_mem
    exact ih _ ((smaller p hd i s v hv).trans_eq (congrArg wt he))
def basis : Basis (Box ι a) ℝ (Poly ι ⧸ relations a p) :=
  Basis.mk (independent p hd) (by
    intro x _
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mkₐ ℝ (relations a p) r ∈ _
    rw [r.as_sum,map_sum]
    apply Submodule.sum_mem
    intro v _
    rw [show monomial v (coeff v r) = coeff v r • (monomial v (1:ℝ)) by
      rw [smul_monomial,smul_eq_mul,mul_one],map_smul]
    exact Submodule.smul_mem _ _ (spanning p hd v))
def boxEquiv [Fintype ι] : Box ι a ≃ (ι → Fin a) where
  toFun v i := ⟨v.val i,v.prop i⟩
  invFun v := ⟨Finsupp.equivFunOnFinite.symm (fun i => (v i).val),by
    intro i; simpa using (v i).isLt⟩
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
end
end MAIS.O4.V2.Diamond
open scoped BigOperators Classical
open MvPolynomial Module SignType
namespace MAIS.O4.V2.Diamond
noncomputable section
variable {ι J : Type} {a : ℕ}
variable (p : ι → Poly ι) (hd : ∀ i, (p i).totalDegree < a)
theorem system_iff (a : ℕ) (x : ι → ℝ) :
    (∀ g ∈ relations a p, aeval x g = 0) ↔ ∀ i, x i ^ a = aeval x (p i) := by
  constructor
  · intro h i
    have hh := h (equations a p i) (Ideal.subset_span (Set.mem_range_self (f:=equations a p) i))
    simpa [equations,sub_eq_zero] using hh
  · intro h
    have hi : relations a p ≤ RingHom.ker (aeval x : Poly ι →ₐ[ℝ] ℝ).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change aeval x (equations a p i) = 0
      simp [equations,h]
    exact fun g hg => hi hg
variable [Fintype ι]
def ord (ι : Type) [Fintype ι] (a : ℕ) : Box ι a ≃ Fin (a ^ Fintype.card ι) := boxEquiv.trans (Fintype.equivFinOfCardEq (by simp))
def powerBasis : Basis (Fin (a ^ Fintype.card ι)) ℝ (Poly ι ⧸ relations a p) := (basis p hd).reindex (ord ι a)
end
end MAIS.O4.V2.Diamond
end
namespace MAIS.O4.V2.Symbolic
noncomputable section
open Diamond MvPolynomial
variable {ι S : Type} [CommRing S]
variable (p : ι → MvPolynomial ι S) (v : S →+* ℝ)
def specialized : ι → Poly ι := fun i => MvPolynomial.map v (p i)
end
end MAIS.O4.V2.Symbolic
namespace MAIS.O4.V2.Decision
noncomputable section
open Diamond MvPolynomial MAIS.PolynomialBranches
variable {ι J κ β : Type} (w : κ → Expr β)
abbrev K (κ : Type) := MvPolynomial κ ℚ
abbrev P (κ ι : Type) := MvPolynomial ι (K κ)
def setting (x : β → ℝ) : K κ →+* ℝ := (aeval (fun i => Expr.eval x (w i))).toRingHom
end
end MAIS.O4.V2.Decision
namespace MAIS.O4.V2.Cells
noncomputable section
open Decision
structure Leaf (κ ι : Type) where
  body : P κ ι
  guards : List (P κ ι)
end
end MAIS.O4.V2.Cells
namespace MAIS.O4.V2.Assembly
noncomputable section
open Physical QR Decision Diamond Cells MvPolynomial MAIS.PolynomialBranches
variable {n m : ℕ}
abbrev β := Option Inputs
abbrev κ := Option β
def a (m : ℕ) := T m + 7
def b (m : ℕ) := 2*T m + 3
def weights (m : ℕ) : κ → Expr β
  | none => .inv (.polynomial (C ((a m : ℚ)+1) * X none ^ b m))
  | some i => .polynomial (X i)
def atδ (q h y δ : ℝ) : β → ℝ := fun i => Option.elim i δ (input q h y)
abbrev Chart (n m : ℕ) := Leaf κ (Coord n m)
def equation (c : Chart n m) (i : Coord n m) : P κ (Coord n m) := C (X none) * pderiv i c.body
end
end MAIS.O4.V2.Assembly
namespace MAIS.SymmetricElimination
open Matrix QuadraticMap SignType
def indices (n : ℕ) : List (Fin n × Fin n) := (List.finRange n).flatMap fun i => (List.finRange n).map (i, ·)
def movePivot {K : Type*} {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (i : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  let pivot : Fin (n+1) := ⟨0, Nat.succ_pos n⟩
  A.submatrix (Equiv.swap pivot i) (Equiv.swap pivot i)
def addCoordinate {K : Type*} [CommRing K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (i j : Fin n) : Matrix (Fin n) (Fin n) K :=
  (transvection j i 1).transpose * A * transvection j i 1
def pivotMatrix {K : Type*} [CommRing K] [DecidableEq K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    Option (Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
  match (List.finRange (n + 1)).find? (fun i => decide (A i i ≠ 0)) with
  | some i => some (movePivot A i)
  | none => ((indices (n + 1)).find? (fun ij => decide (A ij.1 ij.2 ≠ 0))).map
      fun (i, j) => movePivot (addCoordinate A i j) i
def schurComplement {K : Type*} [Sub K] [Mul K] [Div K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  let pivot : Fin (n+1) := ⟨0, Nat.succ_pos n⟩
  fun i j => A i.succ j.succ - A i.succ pivot * A pivot j.succ / A pivot pivot
def matrixSignature {K : Type*} [Field K] [LinearOrder K] :
    {n : ℕ} → Matrix (Fin n) (Fin n) K → ℤ
  | 0, _ => 0
  | _ + 1, A =>
    match pivotMatrix A with
    | none => 0
    | some B => (sign (B 0 0) : ℤ) + matrixSignature (schurComplement B)
end MAIS.SymmetricElimination
namespace MAIS.PolynomialSigns
noncomputable section
open SignType
def indicatorCoeff : SignType → Fin 3 → ℚ
  | .zero => ![1, 0, -1]
  | .neg => ![0, -1 / 2, 1 / 2]
  | .pos => ![0, 1 / 2, 1 / 2]
end
end MAIS.PolynomialSigns
namespace MAIS.O4.V2.Trace
noncomputable section
open Module SignType MvPolynomial MAIS.PolynomialSigns MAIS.SymmetricElimination
variable {ι κ : Type} {A : Type} [CommRing A] [Algebra ℝ A] [Fintype κ] [DecidableEq κ]
def hermite (b : Basis κ ℝ A) (g : A) : Matrix κ κ ℝ := fun i j => ∑ k, b.repr (g * b i * b j * b k) k
abbrev Coord (I : Ideal (MvPolynomial ι ℝ)) := MvPolynomial ι ℝ ⧸ I
variable {J : Type} {d : ℕ} {I : Ideal (MvPolynomial ι ℝ)} [Fintype J] [DecidableEq J]
def query (b : Basis (Fin d) ℝ (Coord I)) (g : MvPolynomial ι ℝ) : ℚ := (matrixSignature (hermite b (Ideal.Quotient.mk I g)) : ℚ)
def count (b : Basis (Fin d) ℝ (Coord I)) (p : J → MvPolynomial ι ℝ)
    (s : J → SignType) : ℚ :=
  ∑ e : J → Fin 3, (∏ i, indicatorCoeff (s i) (e i)) *
      query b (∏ i, p i ^ (e i).val)
end
end MAIS.O4.V2.Trace
namespace MAIS.O4.V2.Pencil
noncomputable section
open Set MvPolynomial Diamond
def H (b : ℝ) : ℝ := -b^5/960 + 43*b^3/192 + 41*b^2/64 + 307*b/1536 + 1/16
def C (b : ℝ) : ℝ := b^5/1920 + b^4/128 - 7*b^3/384 + b^2/64 + 365*b/3072 + 211/3072
def N (b : ℝ) : ℝ := -64*b^9 - 576*b^8 + 19712*b^7 + 269760*b^6 + 450384*b^5 -
  745520*b^4 - 493120*b^3 - 1029000*b^2 - 1423805*b + 26515
def E (y : ℝ) : ℝ := 750484034691191292601121627925811036160000*y^9 -
  13426235790964480200219682519235161376161792000*y^8 +
  1604703869202207126892126656158098739876908236800*y^7 -
  367776041123678246585572054264811905433327999385600*y^6 +
  1657291849502675333942387100250615616037734993362944*y^5 -
  1168487355440531457608406443492005939866926674083840*y^4 +
  346126127339173326114167316412838882868507747287040*y^3 -
  49878414103029156596419155980438739400438485811200*y^2 +
  3183461781477679148432986163558776893183022118400*y -
  50760737903207302575039040149396269923526990451
def rhs (_ : Unit) : Poly Unit := MvPolynomial.C (1/64) *
  (MvPolynomial.C (-576)*X ()^8 + MvPolynomial.C 19712 * X ()^7 +
   MvPolynomial.C 269760 * X ()^6 + MvPolynomial.C 450384 * X ()^5 +
   MvPolynomial.C (-745520)*X ()^4 + MvPolynomial.C (-493120)*X ()^3 +
   MvPolynomial.C (-1029000)*X ()^2 + MvPolynomial.C (-1423805)*X () +
   MvPolynomial.C 26515)
theorem deg (i : Unit) : (rhs i).totalDegree < 9 := by
  unfold rhs
  refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
  rw [totalDegree_C,zero_add]
  repeat' first | apply lt_of_le_of_lt (totalDegree_add _ _); apply max_lt
                | apply lt_of_le_of_lt (totalDegree_mul _ _); rw [totalDegree_C,zero_add]
  all_goals norm_num [totalDegree_X_pow,totalDegree_X]
def HH : Poly Unit := MvPolynomial.C (-1/960)*X ()^5 + MvPolynomial.C (43/192)*X ()^3 +
    MvPolynomial.C (41/64)*X ()^2 + MvPolynomial.C (307/1536)*X () + MvPolynomial.C (1/16)
def CC : Poly Unit := MvPolynomial.C (1/1920)*X ()^5 + MvPolynomial.C (1/128)*X ()^4 +
    MvPolynomial.C (-7/384)*X ()^3 + MvPolynomial.C (1/64)*X ()^2 +
    MvPolynomial.C (365/3072)*X () + MvPolynomial.C (211/3072)
def tests (y : ℝ) : Bool → Poly Unit
  | false => X () * (MvPolynomial.C (1/2) - X ())
  | true => MvPolynomial.C (y-1/4) * HH + MvPolynomial.C 3 * CC ^ 2
def count (y : ℝ) : ℚ := Trace.count (powerBasis rhs deg) (tests y) (fun _ => 1)
def invH : Poly Unit :=
  MvPolynomial.C (1287325906988305347235554668544/2141981367840117986058109459168457) * X ()^8 +
  MvPolynomial.C (11833255122540692808784374420480/2141981367840117986058109459168457) * X ()^7 +
  MvPolynomial.C (-394531082175704615261531275054080/2141981367840117986058109459168457) * X ()^6 +
  MvPolynomial.C (-5504429546960445167019271349626368/2141981367840117986058109459168457) * X ()^5 +
  MvPolynomial.C (-527380934370993436330581087762432/112735861465269367687268918903603) * X ()^4 +
  MvPolynomial.C (14299338692158416705789966392333952/2141981367840117986058109459168457) * X ()^3 +
  MvPolynomial.C (14026879264619064979580400605784192/2141981367840117986058109459168457) * X ()^2 +
  MvPolynomial.C (19484048617288064691505672167925440/2141981367840117986058109459168457) * X ()^1 +
  MvPolynomial.C (31900450044794867614710306488861376/2141981367840117986058109459168457)
abbrev Face : Type := Poly Unit ⧸ relations 9 rhs
def project : Poly Unit →ₐ[ℝ] Face := Ideal.Quotient.mkₐ ℝ (relations 9 rhs)
def basis9 : Module.Basis (Fin 9) ℝ Face := (powerBasis rhs deg).reindex (finCongr (by simp))
def rep : Face →ₐ[ℝ] Matrix (Fin 9) (Fin 9) ℝ := Algebra.leftMulMatrix basis9
def alpha := - project (tests 0 true) * project invH
def characteristic := (rep alpha).charpoly
section
variable {F : Type} [CommRing F] [Algebra ℝ F] {k : ℕ}
variable (r : F →ₐ[ℝ] Matrix (Fin k) (Fin k) ℝ)
def volume (x : F) : ℝ := (r x).det
def linearChar (x : F) : Polynomial ℝ := (r x).charpoly
end
def Certified (y : ℝ) : Prop :=
  (1985:ℝ)/86218 < y ∧ y < (3947:ℝ)/171437 ∧
  (E y = 0 ∧ ∀ t ∈ Icc ((1985:ℝ)/86218) ((3947:ℝ)/171437), E t = 0 → t = y) ∧
  characteristic.natDegree = 9 ∧ characteristic.eval y = 0 ∧
  volume rep (project HH) ≠ 0 ∧
  (∀ t, volume rep (project (tests t true)) = (linearChar rep alpha).eval t * volume rep (project HH)) ∧
  (∀ t : ℝ, count t = if y < t then 1 else 0) ∧
  count (1985/86218) = 0 ∧ count (3947/171437) = 1
end
end MAIS.O4.V2.Pencil
noncomputable section
namespace MAIS.O4.Rank
open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}
theorem attainment (n m : ℕ) (hS : 0 ≤ S) (hu : S < 1) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    ∃ W : Net n m, ∃ b : X m, optimum S c W b := by
  sorry
theorem theorem1 (hn : 2 ≤ n) (hm : n < m) (hS : 0 ≤ S) (hu : S < 1) :
    (∀ d : ℝ, 0 ≤ d → d < 1/(n:ℝ) →
      frontier m n S d = ((m - n : ℕ) : ℝ) * variance S) ∧
    frontier m n S (1 / (n:ℝ)) < ((m - n : ℕ) : ℝ) * variance S ∧
    ∃ d : ℝ, IsLeast (meeting m n S) d ∧ 1/(n:ℝ) ≤ d := by
  sorry
theorem proposition2 {W : Net n m} {b : X m}
    (hm : n < m) (hS : 0 ≤ S) (hu : S < 1) (hc : 0 ≤ c) (h : optimum S c W b) :
    W.rank = n ∧
      ∀ i, row S W b i ≤ variance S ∧
        (W.col i ∉ remaining W i ↔ row S W b i = 0) ∧
        (row S W b i = 0 ↔
          b i = 0 ∧ ∀ j, (W.transpose * W) i j = if j = i then 1 else 0) := by
  sorry
end MAIS.O4.Rank
namespace MAIS.O4.Dense
open SparseUniform O4FirstCap Rank
theorem dense_side {n m : ℕ} {S : ℝ} (hn : 3 ≤ n) (hm : m = n+1)
    (hS : 0 ≤ S) (hu : S ≤ 1/16000) :
    (frontier m n S 1 + 103253/40500000000 ≤ frontier 3 2 S 1) ∧
    (∀ (W : Net n m) (b : X m), optimum S 1 W b →
      ∀ z : X m, nullLine W z → 4 ≤ supportSize z) := by
  sorry
end MAIS.O4.Dense
namespace MAIS.O4.Endpoint
open O4FirstCap Rank SparseUniform
theorem fixed_density :
    (∀ᶠ q in small, 0 < q ∧ q < 1 ∧ 0 < alpha q ∧ 0 < beta q ∧
       Tendsto (fun c : ℝ => (P q c-P q 1-alpha q*(1-c))/(Real.sqrt (1-c))^3)
         (𝓝[<] 1) (𝓝 (beta q)) ∧ ¬ Extension (P q)) ∧
    Tendsto (fun q => alpha q/q) small (𝓝 (1/3)) ∧
    Tendsto (fun q => beta q/q^2) small (𝓝 (Real.sqrt 2/8)) := by
  sorry
theorem no_finite_partition : ∀ᶠ q in small, ¬ Partition (P q) := by
  sorry
end MAIS.O4.Endpoint
namespace MAIS.O4.Select
open O4FirstCap Rank Set MeasureTheory SparseUniform
variable {m n : ℕ} {s z c : ℝ}
def candidates (n m : ℕ) (s : ℝ) : Finset ℝ := by
  sorry
def caps (n m : ℕ) (s z : ℝ) : Finset ℝ := by
  sorry
theorem candidates_iff (n m : ℕ) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (z : ℝ) :
    z ∈ candidates n m s ↔
      ∃ u : V n m → ℝ, IsLocalMin (cost s) u ∧ cost s u = z := by
  sorry
theorem caps_iff (hm : n ≤ m) (hs : 0 ≤ s) (hu : s < 1) (hz : z = frontier m n s 1)
    (c : ℝ) :
    c ∈ caps n m s z ↔ IsLeast (meeting m n s) c := by
  sorry
theorem selector (hm : n ≤ m) (hs : 0 ≤ s) (hu : s < 1) (ha : IsAlgebraic ℚ s) :
    (∀ y ∈ candidates n m s, IsAlgebraic ℚ y ∧
      ∃ W : Net n m, ∃ b : X m, stressEq s W b ∧ tiedRisk s W b = y) ∧
    ∃ z c, IsLeast (↑(candidates n m s) : Set ℝ) z ∧ z = frontier m n s 1 ∧
      caps n m s z = {c} ∧ IsLeast (meeting m n s) c ∧
      IsAlgebraic ℚ z ∧ IsAlgebraic ℚ c ∧ projection n m s z = Icc (c^2) 1 := by
  sorry
end MAIS.O4.Select
namespace MAIS.O4.V2.Assembly
open O4FirstCap Rank
variable {n m : ℕ}
def table (n m : ℕ) (hm : 0 < m) : Table := by
  sorry
theorem correct (hn : 0 < n) (hm : n ≤ m) :
    Correct n m (table n m (hn.trans_le hm)) := by
  sorry
theorem theorem3 (hn : 2 ≤ n) (hm : n < m) (hq : 0 < q) (hq' : q < 1) :
    let t := table n m (Nat.zero_lt_of_lt hm)
    Correct n m t ∧
    (∀ c ∈ Icc (0:ℝ) 1, IsLeast (↑(losses t n m q c) : Set ℝ) (frontier m n (1-q) c)) ∧
    ∃ L h, IsLeast (↑(losses t n m q 1) : Set ℝ) L ∧ L = frontier m n (1-q) 1 ∧
      IsLeast (↑(squares t q L) : Set ℝ) h ∧ IsLeast (meeting m n (1-q)) (Real.sqrt h) := by
  sorry
end MAIS.O4.V2.Assembly
namespace MAIS.O4.V2.Exact
open Filter Set Polynomial SignType O4FirstCap Rank
theorem effective {n m : ℕ} (hn : 2 ≤ n) (hm : n < m) :
    ∃ g₁ g₂ : Gate Inputs, ∀ (q c : ℝ) (Q C : Name),
      Q.rep q → C.rep c → IsAlgebraic ℚ q → IsAlgebraic ℚ c → 0 < q → q < 1 → c ∈ Icc (0:ℝ) 1 →
      Computes g₁ Q C (frontier m n (1-q) c) ∧
      ∃ z, IsLeast (meeting m n (1-q)) z ∧ Computes g₂ Q C z := by
  sorry
end MAIS.O4.V2.Exact
namespace MAIS.O4.V2.Recover
open Physical QR Rank O4FirstCap MAIS.PolynomialBranches
section
variable {ι : Type} {d n m : ℕ} {q h y : ℝ}
variable (e : Coord n m ≃ Fin d)
theorem recover (hn : 0 < n) (hm : n ≤ m) (hq : 0 < q) (hq' : q < 1) (hh : h ∈ Icc (0:ℝ) 1) :
    let L := frontier m n (1-q) (Real.sqrt h)
    ∃ w : V n m, optimum (n:=n) (m:=m) (1-q) (Real.sqrt h) (ofChart w).1 (ofChart w).2 ∧
      ∀ i : Coord n m, IsLeast {a : ℝ | ∀ᶠ δ in 𝓝[>] (0:ℝ), strict e i w q h L a δ} (w i) := by
  sorry
end
end MAIS.O4.V2.Recover
namespace MAIS.O4.V2.Recover
open Physical QR Rank O4FirstCap MAIS.PolynomialBranches
variable {n m d : ℕ} {q h y : ℝ}
variable (e : Coord n m ≃ Fin d)
section
variable (i : Coord n m)
def test (e : Coord n m ≃ Fin d) (i : Coord n m) : SignTree (Option (Info n m)) Bool := by
  sorry
theorem correct (x : V n m) (a : ℝ) (hq : 0 < q) (hq' : q < 1) (hh : 0 ≤ h) :
    (test e i).run (fun j => Option.elim j a (prefixData e i x q h y)) = true ↔
      bound e i x q h y a := by
  sorry
end
theorem ordered_coordinate (hn : 0 < n) (hm : n ≤ m) (hq : 0 < q) (hq' : q < 1)
    (hh : h ∈ Icc (0:ℝ) 1) :
    let L := frontier m n (1-q) (Real.sqrt h)
    ∃ w : V n m, optimum (n:=n) (m:=m) (1-q) (Real.sqrt h) (ofChart w).1 (ofChart w).2 ∧
      ∀ j, IsLeast (↑(accepted (test e j) (prefixData e j w q h L) (-M m q) (M m q)) : Set ℝ) (w j) := by
  sorry
end MAIS.O4.V2.Recover
namespace MAIS.O4.V2.Assembly
open Physical QR Decision Diamond Cells MvPolynomial MAIS.PolynomialBranches
variable {n m : ℕ}
theorem actual_size (hm : n ≤ m) (c : Chart n m) (hc : c.body.totalDegree ≤ T m+6)
    (q h y δ : ℝ) :
    Module.finrank ℝ (Poly (Coord n m) ⧸ relations (a m)
      (Symbolic.specialized (equation c) (setting (weights m) (atδ q h y δ)))) =
    (m*(m+3)+7)^(n*m - n*(n-1)/2+m) := by
  sorry
end MAIS.O4.V2.Assembly
namespace MAIS.O4.V2.Pencil
open Set MvPolynomial Diamond
theorem physical_certified :
    Certified (O4FirstCap.frontier 3 2 (3/4) (1/2)) := by
  sorry
end MAIS.O4.V2.Pencil
end
