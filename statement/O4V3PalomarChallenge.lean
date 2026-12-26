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
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Rat.Encodable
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
/-! # Coherence caps for tied ReLU reconstruction
Published version 3, DOI 10.5281/zenodo.25299726.
Physical risk, first packing cap, rank and dense comparisons, finite
stationary selection, arbitrary-real ordered roots, algebraic-input exact
evaluation, quotient sizes, optimizer recovery, exact global degree-nine
example, and fixed-positive-sparsity endpoint obstruction. No supplemental
phase-cell, planar-grid, cap approximation or later Q979 results.
The four implementation declarations (finite candidates and cap candidates,
sublevel table, recovery test) are supplied on the proof side with exact
semantic anchors. All physical models and output notions are explicit. -/
open MeasureTheory Set Filter
open scoped Classical Topology BigOperators
namespace MAIS
noncomputable section
/-- The scalar ReLU activation. -/
noncomputable def relu (x : ℝ) : ℝ := max 0 x
/-- Variance of one input coordinate of the sparse-uniform law. -/
def variance (s : ℝ) : ℝ := (1 - s) * (1 + 3 * s) / 12
end
end MAIS
namespace MAIS.SparseUniform
noncomputable section
/-- One input coordinate: an atom at zero mixed with uniform Lebesgue measure on [0,1]. -/
def coordinateLaw (s : ℝ) : Measure ℝ :=
  ENNReal.ofReal s • Measure.dirac 0 +
    ENNReal.ofReal (1 - s) • (volume.restrict (Icc 0 1))
/-- Independent product law on the m input coordinates. -/
def inputLaw (m : ℕ) (s : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ => coordinateLaw s
end
end MAIS.SparseUniform
namespace MAIS.O4FirstCap
noncomputable section
open SparseUniform
/-- Sum of the coordinate squared reconstruction risks for a tied linear encoder and ReLU decoder. -/
noncomputable def tiedRisk {n m : ℕ} (S : ℝ) (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∫ x, (x i - relu (b i + ∑ j, (W.transpose * W) i j * x j)) ^ 2 ∂inputLaw m S
/-- The pairwise normalized cap on off-diagonal entries of the Gram matrix, stated without division. -/
def gramCap {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (c : ℝ) : Prop :=
  ∀ i j, i ≠ j → |(W.transpose * W) i j| ≤
    c * Real.sqrt ((W.transpose * W) i i) * Real.sqrt ((W.transpose * W) j j)
/-- Risk values actually attained by networks satisfying the Gram cap. -/
def attainableRisk (m n : ℕ) (S c : ℝ) : Set ℝ :=
  {z | ∃ W : Matrix (Fin n) (Fin m) ℝ, ∃ b : Fin m → ℝ,
    gramCap W c ∧ z = tiedRisk S W b}
/-- Infimum of attained risk values at the specified cap. -/
noncomputable def frontier (m n : ℕ) (S c : ℝ) : ℝ := sInf (attainableRisk m n S c)
end
end MAIS.O4FirstCap
namespace MAIS.O4.Rank
noncomputable section
open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}
/-- The real input or output coordinate vector of width m. -/
abbrev X (m : ℕ) := Fin m → ℝ
/-- Real n-by-m encoder matrix. -/
abbrev Net (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ
/-- Affine decoder preactivation of one Gram row. -/
def affineRow (g : X m) (d : ℝ) (x : X m) : ℝ :=
  d + ∑ k, g k * x k
/-- Squared error of the associated reconstructed input coordinate. -/
def err (g : X m) (d : ℝ) (j : Fin m) (x : X m) : ℝ :=
  (x j - relu (affineRow g d x)) ^ 2
/-- Expected squared error of one decoded coordinate. -/
def row (S : ℝ) (W : Net n m) (b : X m) (j : Fin m) : ℝ :=
  ∫ x, err ((W.transpose * W) j) (b j) j x ∂inputLaw m S
/-- A feasible encoder/bias pair reaching the physical risk frontier. -/
def optimum (S c : ℝ) (W : Net n m) (b : X m) : Prop :=
  gramCap W c ∧ tiedRisk S W b = frontier m n S c
/-- Span of all encoder columns except the distinguished one. -/
def remaining (W : Net n m) (i : Fin m) : Submodule ℝ (X n) :=
  Submodule.span ℝ (W.col '' {j | j ≠ i})
/-- Feasible caps in [0,1] which attain the unrestricted cap-one frontier. -/
def meeting (m n : ℕ) (S : ℝ) : Set ℝ :=
  {d | d ∈ Icc (0 : ℝ) 1 ∧ frontier m n S d = frontier m n S 1}
/-- A normalized generator of the one-dimensional encoder kernel. -/
def nullLine (W : Net n m) (z : X m) : Prop :=
  W.mulVec z = 0 ∧ (∑ i, z i ^ 2) = 1 ∧
    ∀ x : X m, W.mulVec x = 0 → ∃ a : ℝ, ∀ i, x i = a * z i
/-- Number of nonzero coordinates of the null generator. -/
def supportSize (z : X m) : ℕ := (Finset.univ.filter fun i => z i ≠ 0).card
/-- Attainment of the original tied-network risk under a legal cap. -/
theorem attainment (n m : ℕ) (hS : 0 ≤ S) (hu : S < 1) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    ∃ W : Net n m, ∃ b : X m, optimum S c W b := by
  sorry
/-- Exact plateau below the first packing cap, strict drop at that cap, and the first attaining cap. -/
theorem theorem1 (hn : 2 ≤ n) (hm : n < m) (hS : 0 ≤ S) (hu : S < 1) :
    (∀ d : ℝ, 0 ≤ d → d < 1/(n:ℝ) →
      frontier m n S d = ((m - n : ℕ) : ℝ) * variance S) ∧
    frontier m n S (1 / (n:ℝ)) < ((m - n : ℕ) : ℝ) * variance S ∧
    ∃ d : ℝ, IsLeast (meeting m n S) d ∧ 1/(n:ℝ) ≤ d := by
  sorry
/-- Maximal encoder rank and both equivalences characterizing a zero-risk row. -/
theorem proposition2 {W : Net n m} {b : X m}
    (hm : n < m) (hS : 0 ≤ S) (hu : S < 1) (hc : 0 ≤ c) (h : optimum S c W b) :
    W.rank = n ∧
      ∀ i, row S W b i ≤ variance S ∧
        (W.col i ∉ remaining W i ↔ row S W b i = 0) ∧
        (row S W b i = 0 ↔
          b i = 0 ∧ ∀ j, (W.transpose * W) i j = if j = i then 1 else 0) := by
  sorry
end
end MAIS.O4.Rank
namespace MAIS.O4.Dense
noncomputable section
open SparseUniform O4FirstCap Rank
/-- The original uniform dense-side margin and the lower bound on null support. -/
theorem dense_side {n m : ℕ} {S : ℝ} (hn : 3 ≤ n) (hm : m = n+1)
    (hS : 0 ≤ S) (hu : S ≤ 1/16000) :
    (frontier m n S 1 + 103253/40500000000 ≤ frontier 3 2 S 1) ∧
    (∀ (W : Net n m) (b : X m), optimum S 1 W b →
      ∀ z : X m, nullLine W z → 4 ≤ supportSize z) := by
  sorry
end
end MAIS.O4.Dense
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform
/-- The original three-feature/two-dimensional frontier at density q. -/
def P (q : ℝ) : ℝ → ℝ := frontier 3 2 (1-q)
/-- The right neighbourhood filter of zero density. -/
abbrev small := 𝓝[>] (0:ℝ)
/-- The frontier agrees with a function analytic at the cap-one endpoint in a left neighbourhood. -/
def Extension (f : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, AnalyticAt ℝ g 1 ∧ f =ᶠ[𝓝[<] (1:ℝ)] g
/-- Cross-moment polynomial for the ordered two-feature anchor. -/
def cx (q x : ℝ) := q*(x/2+1/3)+q^2*(x^4/24-x^3/6+x^2/4-x/6-5/24)
/-- Second-moment polynomial for the ordered two-feature anchor. -/
def hx (q x : ℝ) := x^2+q*(x^3/3-x^2+x+1/3)+q^2*(-x^4/12+x^2/2-2*x/3-1/4)
/-- First derivative of the cross-moment polynomial. -/
def dc (q x : ℝ) := q/2+q^2*(x^3/6-x^2/2+x/2-1/6)
/-- First derivative of the second-moment polynomial. -/
def dh (q x : ℝ) := 2*x+q*(x^2-2*x+1)+q^2*(-x^3/3+x-2/3)
/-- Stationary numerator for the anchor moment quotient. -/
def stat (q x : ℝ) := 2*dc q x*hx q x-dh q x*cx q x
/-- Selected real stationary root in the indicated positive interval. -/
def root (q : ℝ) := if h : ∃ x : ℝ, 0 < x ∧ x < q^2 ∧ stat q x = 0 then
    Classical.choose h else 0
/-- Scale of the two-feature anchor. -/
def A (q : ℝ) := cx q (root q)/hx q (root q)
/-- Offset of the two-feature anchor. -/
def B (q : ℝ) := A q * root q
/-- Coefficient in the one-dimensional clipped loss. -/
def J (a : ℝ) := (a+1)/(3*a^2)
/-- Auxiliary derivative polynomial for the anchor. -/
def vg (a g b : ℝ) := (a-1)/2+b+2*g/3+J a*((b+g)^3/g-(b+g)^4/(4*g^2))
/-- Slope of the ordered anchor loss. -/
def dg (q a g b : ℝ) := q*(1-q)*b^3/(3*g^2)+q^2*vg a g b
/-- Quadratic shift coefficient in the ordered anchor loss. -/
def bb (q a g b : ℝ) := (1-q)^2+q*(1-q)*(1-b/g)+q^2*(1+3*J a*(b+g)^2/(2*g))
/-- Cubic shift coefficient in the ordered anchor loss. -/
def cc (q a g b : ℝ) := -q*(1-q)/(3*g)+q^2*J a*(b+g)/g
/-- First ordered-anchor coefficient evaluated on the selected anchor. -/
def slope (q : ℝ) := dg q (A q) (-A q) (B q)
/-- Second ordered-anchor coefficient evaluated on the selected anchor. -/
def curvature (q : ℝ) := bb q (A q) (-A q) (B q)
/-- Third ordered-anchor coefficient evaluated on the selected anchor. -/
def skew (q : ℝ) := cc q (A q) (-A q) (B q)
/-- Second central moment in density coordinates. -/
def sigma (q : ℝ) := q/3-q^2/4
/-- Third central moment in density coordinates. -/
def kappa (q : ℝ) := q/4-q^2/2+q^3/4
/-- Expectation with respect to two independent sparse-uniform coordinates. -/
def mean (q : ℝ) (f : ℝ → ℝ → ℝ) :=
  ∫ x, ∫ y, f x y ∂coordinateLaw (1-q) ∂coordinateLaw (1-q)
/-- Positive-part squared moment. -/
def pos2 (q g t b : ℝ) := mean q fun x y => relu (g*y+(t*x+b))^2
/-- Negative-part cubed moment. -/
def neg3 (q g t b : ℝ) := mean q fun x y => min (g*y+(t*x+b)) 0 ^ 3
/-- Positive-part first moment in the singleton profile. -/
def lag (q b : ℝ) := mean q fun x y => relu (b-x-y)
/-- Stationary equation for the singleton offset. -/
def equation (q b : ℝ) := 2*(1-q)*lag q b+q/2*(b-q)
/-- Selected singleton-profile offset in the indicated positive interval. -/
def offset (q : ℝ) := if h : ∃ b, 0 < b ∧ b < q ∧ equation q b = 0 then
    Classical.choose h else 0
/-- Height parameter from the selected singleton profile. -/
def height (q : ℝ) := 3*(q-offset q)/2
/-- Auxiliary tail loss at the stationary offset. -/
def tailLoss (q : ℝ) :=
  (1-q)*pos2 q (-1) (-1) (offset q)+q/4*(offset q-q)^2
/-- Isotropic quadratic coefficient. -/
def iso (q : ℝ) := sigma q * (curvature q+q)
/-- Leading profile-rate coefficient. -/
def rate (q : ℝ) := 4*slope q+2*iso q+tailLoss q
/-- Third-order singleton and anchor correction. -/
def thirdTerm (q g t u b : ℝ) :=
  -slope q*u*(g+t)^2+skew q*kappa q*(g^3+t^3)+(2*q/3)*neg3 q g t b
/-- Square-root scaling of the anchor. -/
def rho (q : ℝ) := Real.sqrt (A q/2)
/-- Cap-coordinate first coefficient at fixed positive density. -/
def alpha (q : ℝ) := rate q*(A q/2)
/-- Cap-coordinate coefficient of order three-halves at fixed positive density. -/
def beta (q : ℝ) := rho q ^ 3 * (thirdTerm q (-1) (-1) (height q) (offset q)+rate q*height q)
/-- Expansion with positive coefficients at fixed q, then the two coefficient limits as q tends to zero from above. -/
theorem fixed_density :
    (∀ᶠ q in small, 0 < q ∧ q < 1 ∧ 0 < alpha q ∧ 0 < beta q ∧
       Tendsto (fun c : ℝ => (P q c-P q 1-alpha q*(1-c))/(Real.sqrt (1-c))^3)
         (𝓝[<] 1) (𝓝 (beta q)) ∧ ¬ Extension (P q)) ∧
    Tendsto (fun q => alpha q/q) small (𝓝 (1/3)) ∧
    Tendsto (fun q => beta q/q^2) small (𝓝 (Real.sqrt 2/8)) := by
  sorry
/-- An interval partition analytic at the right endpoint of each interior branch. -/
def Partition (f : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ a : Fin (n+1) → ℝ, StrictMono a ∧ a 0 = 0 ∧ a (Fin.last n) = 1 ∧
    ∀ i : Fin n, ∃ g : ℝ → ℝ, AnalyticAt ℝ g (a i.succ) ∧
      EqOn f g (Ioo (a i.castSucc) (a i.succ))
/-- For all sufficiently small positive q, the original cap frontier has no such partition. -/
theorem no_finite_partition : ∀ᶠ q in small, ¬ Partition (P q) := by
  sorry
end
end MAIS.O4.Endpoint
namespace MAIS.O4.Rank
noncomputable section
open SparseUniform O4FirstCap
variable {n m : ℕ}
/-- Physical preactivation of a tied decoder row. -/
def score (W : Net n m) (b : X m) (i : Fin m) : X m → ℝ :=
  affineRow ((W.transpose * W) i) (b i)
/-- Residual restricted to the active ReLU region. -/
def active (z x : ℝ) : ℝ := if 0 < z then z - x else 0
/-- Active residual for a row at an actual input. -/
def residue (W : Net n m) (b : X m) (i : Fin m) (x : X m) :=
  active (score W b i x) (x i)
/-- Expected outer-product stress matrix in the tied coordinates. -/
def stress (S : ℝ) (W : Net n m) (b : X m) : Net m m :=
  fun i j => ∫ x, residue W b i x * x j ∂inputLaw m S
end
end MAIS.O4.Rank
namespace MAIS.O4.Select
noncomputable section
open O4FirstCap Rank Set MeasureTheory SparseUniform
variable {m n : ℕ} {s z c : ℝ}
/-- Actual matrix and bias stationarity equations. -/
def stressEq (S : ℝ) (W : Net n m) (b : X m) : Prop :=
  W * (stress S W b + (stress S W b).transpose) = 0 ∧
    ∀ j, (∫ x, residue W b j x ∂inputLaw m S) = 0
/-- Separate coordinates for the encoder matrix and the bias. -/
abbrev V (n m : ℕ) := (Fin n × Fin m) ⊕ Fin m
/-- Encoder component of a parameter vector. -/
def matrix (v : V n m → ℝ) : Net n m := fun i j => v (.inl (i,j))
/-- Bias component of a parameter vector. -/
def bias (v : V n m → ℝ) : X m := fun j => v (.inr j)
/-- Exact original physical risk on those coordinates. -/
def cost (s : ℝ) (v : V n m → ℝ) := tiedRisk s (matrix v) (bias v)
/-- Gram-cap squares attainable by stationary encoders at the specified loss. -/
def projection (n m : ℕ) (s z : ℝ) : Set ℝ :=
  {h | h ∈ Icc (0:ℝ) 1 ∧ ∃ W : Net n m, ∃ b : X m, stressEq s W b ∧ tiedRisk s W b = z ∧
      ∀ i j, i ≠ j → ((W.transpose * W) i j)^2 ≤ h * (W.transpose * W) i i * (W.transpose * W) j j}
/-- Exact set of physical local-minimum risk values on the allowed sparsity range.
The algorithm returning it is supplied by the Solution and specified by candidates_iff. -/
def candidates (n m : ℕ) (s : ℝ) : Finset ℝ := by
  sorry
/-- Computed first-cap candidate set at the unrestricted optimal risk.
The Solution must constrain its value by caps_iff. -/
def caps (n m : ℕ) (s z : ℝ) : Finset ℝ := by
  sorry
/-- Exact membership of the finite stationary program: all and only physical local-minimum risk values. -/
theorem candidates_iff (n m : ℕ) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (z : ℝ) :
    z ∈ candidates n m s ↔
      ∃ u : V n m → ℝ, IsLocalMin (cost s) u ∧ cost s u = z := by
  sorry
/-- At the physical optimum, the computed candidate caps are exactly the least achieving caps. -/
theorem caps_iff (hm : n ≤ m) (hs : 0 ≤ s) (hu : s < 1) (hz : z = frontier m n s 1)
    (c : ℝ) :
    c ∈ caps n m s z ↔ IsLeast (meeting m n s) c := by
  sorry
/-- Every enumerated value is attained by an actual stationary pair, and the least and its cap give the physical optimum and projection. -/
theorem selector (hm : n ≤ m) (hs : 0 ≤ s) (hu : s < 1) (ha : IsAlgebraic ℚ s) :
    (∀ y ∈ candidates n m s, IsAlgebraic ℚ y ∧
      ∃ W : Net n m, ∃ b : X m, stressEq s W b ∧ tiedRisk s W b = y) ∧
    ∃ z c, IsLeast (↑(candidates n m s) : Set ℝ) z ∧ z = frontier m n s 1 ∧
      caps n m s z = {c} ∧ IsLeast (meeting m n s) c ∧
      IsAlgebraic ℚ z ∧ IsAlgebraic ℚ c ∧ projection n m s z = Icc (c^2) 1 := by
  sorry
end
end MAIS.O4.Select
namespace MAIS.PolynomialBranches
noncomputable section
open SignType
/-- Finite decision tree branching on the sign of rational polynomial tests. -/
inductive SignTree (ι : Type*) (α : Type*)
  | leaf (value : α)
  | test (polynomial : MvPolynomial ι ℚ) (next : SignType → SignTree ι α)
namespace SignTree
def run {ι α : Type*} (x : ι → ℝ) : SignTree ι α → α
  | .leaf a => a
  | .test p next => run x (next (sign (MvPolynomial.aeval x p)))
end SignTree
/-- Arithmetic expression in the specialized real parameters. -/
inductive Expr (ι : Type*)
  | polynomial (p : MvPolynomial ι ℚ)
  | add (a b : Expr ι)
  | neg (a : Expr ι)
  | mul (a b : Expr ι)
  | inv (a : Expr ι)
namespace Expr
def eval {ι : Type*} (x : ι → ℝ) : Expr ι → ℝ
  | .polynomial p => MvPolynomial.aeval x p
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
/-- Coefficients of a univariate polynomial in increasing degree. -/
abbrev Coefficients (ι : Type*) := List (Expr ι)
/-- Evaluate each parametric coefficient to obtain the actual real polynomial. -/
def specialize {ι : Type*} (x : ι → ℝ) : Coefficients ι → ℝ[X]
  | [] => 0
  | h :: t => C (h.eval x) + X * specialize x t
end
end MAIS.ParametricPolynomials
namespace MAIS.RealQuantifierElimination
noncomputable section
open SignType Polynomial MAIS.PolynomialBranches MAIS.ParametricPolynomials
open scoped Polynomial
/-- All polynomial labels in a finite Boolean sign tree. -/
def tests {ι : Type*} : SignTree ι Bool → List (MvPolynomial ι ℚ)
  | .leaf _ => []
  | .test p next => p :: (tests (next (-1)) ++ tests (next 0) ++ tests (next 1))
/-- Collect the polynomial coefficients in the distinguished variable. -/
def splitPolynomial {ι : Type*} (p : MvPolynomial (Option ι) ℚ) : Coefficients ι :=
  let q := MvPolynomial.optionEquivLeft ℚ ι p
  List.ofFn fun i : Fin (q.natDegree + 1) => Expr.polynomial (q.coeff i.val)
/-- Finite roots of the specialized tests, with the original zero-polynomial convention. -/
def testRoots {ι : Type*} (t : SignTree (Option ι) Bool) (x : ι → ℝ) : Finset ℝ := by
  classical
  exact (tests t).toFinset.biUnion fun p => (specialize x (splitPolynomial p)).roots.toFinset
end
end MAIS.RealQuantifierElimination
namespace MAIS.O4.V2
noncomputable section
open Polynomial MAIS.PolynomialBranches MAIS.RealQuantifierElimination O4FirstCap Rank Set Select
variable {ι : Type} {n m : ℕ}
/-- Exact input coordinates for density, squared cap, and loss. -/
abbrev Inputs := Option Bool
/-- Boolean sign tree with one branch point at each polynomial test. -/
abbrev Table := SignTree Inputs Bool
/-- Density and one other real input. -/
def pair (q z : ℝ) : Bool → ℝ := fun i => if i then z else q
/-- Bundle the physical parameters in their original order. -/
def input (q h y : ℝ) : Inputs → ℝ := fun i => Option.elim i y (pair q h)
/-- On the original real domain the table tests the genuine physical sublevel set. -/
def Correct (n m : ℕ) (t : Table) : Prop :=
  ∀ ⦃q h y : ℝ⦄, 0 < q → q < 1 → h ∈ Icc (0:ℝ) 1 →
    (t.run (input q h y) = true ↔ frontier m n (1-q) (Real.sqrt h) ≤ y)
/-- Finite candidate root grid, including endpoints. -/
def grid (t : SignTree (Option ι) Bool) (x : ι → ℝ) (l u : ℝ) : Finset ℝ :=
  insert l (insert u ((testRoots t x).filter (fun z => z ∈ Icc l u)))
/-- Exactly the grid points on which the Boolean test accepts. -/
def accepted (t : SignTree (Option ι) Bool) (x : ι → ℝ) (l u : ℝ) : Finset ℝ :=
  (grid t x l u).filter (fun z => t.run (fun i => Option.elim i z x) = true)
/-- Exchange squared cap and loss coordinates. -/
def swap : Inputs → Inputs
  | none => some true
  | some true => none
  | some false => some false
/-- Rename coordinates throughout the same sign tree. -/
def other : Table → Table
  | .leaf b => .leaf b
  | .test p next => .test (MvPolynomial.rename swap p) (fun s => other (next s))
/-- Candidate losses from the actual sign tree over the original interval. -/
def losses (t : Table) (n m : ℕ) (q c : ℝ) : Finset ℝ :=
  accepted t (pair q (c^2)) 0 (((m-n : ℕ) : ℝ) * variance (1-q))
/-- Candidate squared caps from the same sign tree, with coordinates exchanged. -/
def squares (t : Table) (q y : ℝ) : Finset ℝ :=
  accepted (other t) (pair q y) 0 1
end
end MAIS.O4.V2
namespace MAIS.O4.V2.Assembly
noncomputable section
open O4FirstCap Rank
variable {n m : ℕ}
/-- Computed finite sign table at each fixed pair of dimensions. The
 Solution supplies the implementation; Correct is its exact full real
 sublevel specification (the frontier is concrete, not a hole). -/
def table (n m : ℕ) (hm : 0 < m) : Table := by
  sorry
/-- The actual table correctly answers the original sublevel queries for all real inputs in their stated domains. -/
theorem correct (hn : 0 < n) (hm : n ≤ m) :
    Correct n m (table n m (hn.trans_le hm)) := by
  sorry
/-- Dimension-uniform ordered roots determine the original real frontier and the first attaining cap. -/
theorem theorem3 (hn : 2 ≤ n) (hm : n < m) (hq : 0 < q) (hq' : q < 1) :
    let t := table n m (by omega)
    Correct n m t ∧
    (∀ c ∈ Icc (0:ℝ) 1, IsLeast (↑(losses t n m q c) : Set ℝ) (frontier m n (1-q) c)) ∧
    ∃ L h, IsLeast (↑(losses t n m q 1) : Set ℝ) L ∧ L = frontier m n (1-q) 1 ∧
      IsLeast (↑(squares t q L) : Set ℝ) h ∧ IsLeast (meeting m n (1-q)) (Real.sqrt h) := by
  sorry
end
end MAIS.O4.V2.Assembly
namespace MAIS.O4.V2.Exact
open Filter Set Polynomial SignType O4FirstCap Rank
public inductive T (ι : Type) where
  | lit (r : ℚ)
  | var (i : ι)
  | add (p q : T ι)
  | mul (p q : T ι)
open Lean Elab Command in
run_cmd do
  withScope (fun sc => { sc with isPublic := false }) do
    unless ← Mathlib.Deriving.Encodable.mkEncodableInstance #[``T] do
      throwError "Official Encodable handler did not apply to the original T"
@[no_expose] public instance encodableT {ι : Type} [Encodable ι] : Encodable (T ι) := instEncodableT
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
def equal (p q : U) : Bool :=
  decide (∀ i : Fin (max p.deg q.deg + 1), p.rat i.val = q.rat i.val)
def err (l u : ℚ) : U → ℚ
  | .lit _ => 0
  | .var _ => u-l
  | .add p q => p.err l u + q.err l u
  | .mul p q => p.err l u * q.err l u + p.err l u * |q.rat l| + |p.rat l| * q.err l u
def positive (p : U) (l u : ℚ) : Bool := decide (p.err l u < p.rat l)
end T
/-- Finite formulas in rational polynomial signs, with conjunction and disjunction. -/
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
/-- The rational bracket checks a genuine change of sign. -/
def bracket (P : U) (l u : ℚ) := decide (l < u ∧ P.rat l * P.rat u < 0)
/-- Input representation by one exact polynomial and rational isolating interval. -/
structure Name where
  p : U
  l : ℚ
  u : ℚ
/-- Exact real algebraic input represented by the named root. -/
def Name.rep (N : Name) (x : ℝ) := ∀ z : ℝ,
  (N.p.real z = 0 ∧ (N.l : ℝ) < z ∧ z < (N.u : ℝ)) ↔ z = x
/-- Gate isolating the named input coordinate. -/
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
open Lean Elab Command in
run_cmd do
  withScope (fun sc => { sc with isPublic := false }) do
    unless ← Mathlib.Deriving.Encodable.mkEncodableInstance #[``Cert] do
      throwError "Official Encodable handler did not apply to the original Cert"
@[no_expose] instance encodableCert : Encodable Cert := instEncodableCert
/-- The three rational-polynomial components of a common primitive-element certificate. -/
def Cert.v (w : Cert) : Inputs → U
  | some false => w.q
  | some true => w.c
  | none => w.z
/-- Existence of an actual real certificate root and exact output at every such root. -/
def Cert.denotes (w : Cert) (z : ℝ) : Prop :=
  (∃ t ∈ Icc (w.l:ℝ) (w.u:ℝ), w.P.real t = 0) ∧
  ∀ t ∈ Icc (w.l:ℝ) (w.u:ℝ), w.P.real t = 0 → w.z.real t = z
/-- Rational checks on the isolating interval and polynomial sign proofs. -/
def Cert.check (g : Gate Inputs) (w : Cert) : Bool :=
  bracket w.P w.l w.u && (g.sub w.v).check w.P w.pool w.l w.u
/-- Decode and test a particular finite certificate. -/
def attempt (g : Gate Inputs) (k : ℕ) : Option Cert :=
  (Encodable.decode k).filter (Cert.check g)
/-- Search bounded only by the supplied natural input, preserving any earlier accepted certificate. -/
def search (g : Gate Inputs) : ℕ → Option Cert
  | 0 => none
  | k+1 => (search g k).or (attempt g k)
/-- Add the two original input conditions to a gate. -/
def query (g : Gate Inputs) (Q C : Name) : Gate Inputs :=
  .both (Q.test (some false)) (.both (C.test (some true)) g)
/-- Execute the bounded search with actual named inputs. -/
def run (g : Gate Inputs) (Q C : Name) (k : ℕ) := search (query g Q C) k
/-- Eventual production of a certificate and sound exact denotation of every output certificate. -/
def Computes (g : Gate Inputs) (Q C : Name) (z : ℝ) : Prop :=
  (∃ N : ℕ, ∀ k ≥ N, ∃ w, run g Q C k = some w) ∧
  (∀ k w, run g Q C k = some w → w.denotes z)
/-- In fixed valid dimensions, actual algebraic named inputs give exact frontier evaluation and the first attaining cap; this is not the unrestricted real-input effectivity claim. -/
theorem effective {n m : ℕ} (hn : 2 ≤ n) (hm : n < m) :
    ∃ g₁ g₂ : Gate Inputs, ∀ (q c : ℝ) (Q C : Name),
      Q.rep q → C.rep c → IsAlgebraic ℚ q → IsAlgebraic ℚ c → 0 < q → q < 1 → c ∈ Icc (0:ℝ) 1 →
      Computes g₁ Q C (frontier m n (1-q) c) ∧
      ∃ z, IsLeast (meeting m n (1-q)) z ∧ Computes g₂ Q C z := by
  sorry
end MAIS.O4.V2.Exact
namespace MAIS.O4.Rank
noncomputable section
open SparseUniform O4FirstCap
variable {n m : ℕ}
/-- Full real encoder and bias parameters. -/
abbrev Params (n m : ℕ) := (Fin n → X m) × X m
/-- The original physical objective on those parameters. -/
def objective (S : ℝ) (p : Params n m) : ℝ := tiedRisk S (n := n) p.1 p.2
end
end MAIS.O4.Rank
namespace MAIS.O4.V2
noncomputable section
open Rank O4FirstCap
variable {n m : ℕ}
/-- Quadratic slack in the published recovery ball. -/
def radius (q : ℝ) (W : Net n m) (b : X m) : ℝ :=
  1 + 16*m / (Nat.cast (R := ℝ) (3 : ℕ)) + (m:ℝ)*(1+16*m / (Nat.cast (R := ℝ) (3 : ℕ)))^2 -
    q^2 * ((∑ i, ∑ r, (W r i)^2) + ∑ i, (b i)^2)
end
end MAIS.O4.V2
namespace MAIS.O4.V2.Physical
noncomputable section
open Rank O4FirstCap
variable {n m : ℕ}
/-- Pair of feature indices. -/
abbrev Pair (m : ℕ) := Fin m × Fin m
/-- Off-diagonal Gram entries indexed once. -/
abbrev Edge (m : ℕ) := {z : Pair m // z.1 < z.2}
/-- Upper triangular Gram index set. -/
def tri (m : ℕ) : Finset (Pair m) := Finset.univ.filter (fun z => z.1 ≤ z.2)
/-- Original polynomial-size parameter depending on feature width. -/
def T (m : ℕ) := m*(m+3)
/-- Quadratic slack after passing to the parameter pair. -/
def R (q : ℝ) (p : Params n m) : ℝ := radius q (Matrix.of p.1) p.2
/-- Actual Gram entry of the physical encoder. -/
def G (p : Params n m) (i j : Fin m) : ℝ := (Matrix.transpose p.1 * Matrix.of p.1) i j
/-- Signed product of the prescribed Gram entries. -/
def D (p : Params n m) : ℝ := (∏ z ∈ tri m, G p z.1 z.2) * ∏ i, G p i i
/-- Original even-degree power penalty. -/
def J (p : Params n m) : ℝ := (∑ i, ∑ r, (p.1 r i)^(T m+8)) + ∑ i, (p.2 i)^(T m+8)
/-- Squared Gram-cap slack for one edge. -/
def F (h : ℝ) (z : Edge m) (p : Params n m) : ℝ :=
  h * G p z.val.1 z.val.1 * G p z.val.2 z.val.2 - (G p z.val.1 z.val.2)^2
end
end MAIS.O4.V2.Physical
namespace MAIS.O4.V2.QR
noncomputable section
open Rank O4FirstCap
variable {n m : ℕ}
/-- Coordinates retained by the upper-triangular chart, including zero pivots. -/
abbrev Free (n m : ℕ) := {z : Fin n × Fin m // z.1.val ≤ z.2.val}
/-- Chart coordinates augmented by all bias coordinates. -/
abbrev Coord (n m : ℕ) := Free n m ⊕ Fin m
/-- Recover the real encoder and bias with exact zero padding. -/
def ofChart (x : Coord n m → ℝ) : Params n m :=
  (fun i j => if h : i.val ≤ j.val then x (.inl ⟨(i,j),h⟩) else 0,
   fun i => x (.inr i))
end
end MAIS.O4.V2.QR
namespace MAIS.O4.V2.Witness
noncomputable section
variable {E I : Type} [TopologicalSpace E] [Fintype I]
variable (R D L J : E → ℝ) (f : I → E → ℝ) (y : ℝ) (t : ℕ)
/-- The two sign branches of the original signed polynomial penalty. -/
def sign (s : Bool) : ℝ := if s then 1 else -1
/-- Squared negative parts of perturbed guard slacks. -/
def penalty (f : I → E → ℝ) (δ : ℝ) (x : E) : ℝ :=
  ∑ i, (min 0 (f i x + δ))^2
/-- The original strict perturbed objective. -/
def score (s : Bool) (δ : ℝ) (x : E) : ℝ :=
  δ * (sign s * D x) * R x * (y+δ-L x) - penalty f δ x - δ^(2*t+3)*J x
/-- A positive local maximum with the original strict signed guards. -/
def M (δ : ℝ) : Prop := ∃ (s : Bool) (x : E), 0 < R x ∧ 0 < sign s * D x ∧
    0 < score R D L J f y t s δ x ∧ IsLocalMax (score R D L J f y t s δ) x
end
end MAIS.O4.V2.Witness
namespace MAIS.O4.V2.Recover
noncomputable section
open Physical QR Rank O4FirstCap MAIS.PolynomialBranches
section
variable {ι : Type} {d n m : ℕ} {q h y : ℝ}
/-- Only chart coordinates before the selected coordinate are fixed. -/
def fixes (e : ι ≃ Fin d) (k : ℕ) (x z : ι → ℝ) := ∀ j, (e j).val < k → z j = x j
/-- Real optimizer candidates in the triangular chart. -/
abbrev V (n m : ℕ) := Coord n m → ℝ
/-- The original enlarged-ball margin. -/
def bulk (q : ℝ) (x : V n m) := 1 + R q (ofChart x)
/-- Actual recovery feasible set in chart coordinates. -/
def physical (n m : ℕ) (q h y : ℝ) : Set (V n m) :=
  {x | 0 ≤ R q (ofChart x)} ∩ {x | ∀ z, 0 ≤ F h z (ofChart x)} ∩
    {x | objective (1-q) (ofChart x) ≤ y}
/-- One index per squared cap guard, ball, prefix inequality, or coordinate inequality. -/
abbrev Idx (n m : ℕ) := Edge m ⊕ (Unit ⊕ (Coord n m × Bool ⊕ Unit))
/-- The original guard residuals for the recovery optimum. -/
def residual (q h : ℝ) (e : Coord n m ≃ Fin d) (i : Coord n m) (x : V n m) (a : ℝ) :
    Idx n m → V n m → ℝ
  | .inl z, w => F h z (ofChart w)
  | .inr (.inl _), w => R q (ofChart w)
  | .inr (.inr (.inl (j,s))), w =>
      if (e j).val < (e i).val then Witness.sign s * (x j-w j) else 0
  | .inr (.inr (.inr _)), w => a - w i
/-- An actual feasible coordinate not exceeding the proposed threshold. -/
def bound (e : Coord n m ≃ Fin d) (i : Coord n m) (x : V n m) (q h y a : ℝ) :=
  ∃ w ∈ physical n m q h y, fixes e (e i).val x w ∧ w i ≤ a
/-- The perturbed strict witness predicate used in the exact recovery theorem. -/
def strict (e : Coord n m ≃ Fin d) (i : Coord n m) (x : V n m) (q h y a δ : ℝ) :=
  Witness.M (bulk q) (D ∘ ofChart) (objective (1-q) ∘ ofChart)
    (J ∘ ofChart) (residual q h e i x a) y (T m) δ
variable (e : Coord n m ≃ Fin d)
/-- At the true optimum, successive chart coordinates are recovered from actual small-positive-perturbation feasibility. -/
theorem recover (hn : 0 < n) (hm : n ≤ m) (hq : 0 < q) (hq' : q < 1) (hh : h ∈ Icc (0:ℝ) 1) :
    let L := frontier m n (1-q) (Real.sqrt h)
    ∃ w : V n m, optimum (n:=n) (m:=m) (1-q) (Real.sqrt h) (ofChart w).1 (ofChart w).2 ∧
      ∀ i : Coord n m, IsLeast {a : ℝ | ∀ᶠ δ in 𝓝[>] (0:ℝ), strict e i w q h L a δ} (w i) := by
  sorry
end
variable {n m d : ℕ} {q h y : ℝ}
variable (e : Coord n m ≃ Fin d)
/-- The ordered recovery prefix and the physical parameters. -/
abbrev Info (n m : ℕ) := Coord n m ⊕ Inputs
section
variable (i : Coord n m)
/-- The actual known prefix, with later coordinates padded by zeros. -/
def prefixData (x : V n m) (q h y : ℝ) : Info n m → ℝ :=
  Sum.elim (fun j => if (e j).val < (e i).val then x j else 0) (input q h y)
/-- The finite polynomial-sign recovery query, with its exact input type.
Its implementation is supplied by the Solution, with full bound semantics. -/
def test (e : Coord n m ≃ Fin d) (i : Coord n m) : SignTree (Option (Info n m)) Bool := by
  sorry
/-- The actual accepted polynomial-sign recovery query is exactly the original physical prefix bound. -/
theorem correct (x : V n m) (a : ℝ) (hq : 0 < q) (hq' : q < 1) (hh : 0 ≤ h) :
    (test e i).run (fun j => Option.elim j a (prefixData e i x q h y)) = true ↔
      bound e i x q h y a := by
  sorry
end
/-- Original rational-expression radius bound for all recovered coordinates. -/
def M (m : ℕ) (q : ℝ) := Real.sqrt ((1+16*(m:ℝ)/3 + (m:ℝ)*(1+16*m/3)^2)/q^2)
/-- The least accepted polynomial-sign root at each step recovers the original optimizing coordinates. -/
theorem ordered_coordinate (hn : 0 < n) (hm : n ≤ m) (hq : 0 < q) (hq' : q < 1)
    (hh : h ∈ Icc (0:ℝ) 1) :
    let L := frontier m n (1-q) (Real.sqrt h)
    ∃ w : V n m, optimum (n:=n) (m:=m) (1-q) (Real.sqrt h) (ofChart w).1 (ofChart w).2 ∧
      ∀ j, IsLeast (↑(accepted (test e j) (prefixData e j w q h L) (-M m q) (M m q)) : Set ℝ) (w j) := by
  sorry
end
end MAIS.O4.V2.Recover
namespace MAIS.O4.V2.Diamond
noncomputable section
open MvPolynomial
variable {ι : Type}
/-- Polynomials over the real numbers. -/
abbrev Poly (ι : Type) := MvPolynomial ι ℝ
/-- Original monic power equations minus their lower-degree tails. -/
def equations (a : ℕ) (p : ι → Poly ι) (i : ι) : Poly ι := X i ^ a - p i
/-- The ideal generated by the original monic power equations. -/
def relations (a : ℕ) (p : ι → Poly ι) := Ideal.span (Set.range (equations a p))
end
end MAIS.O4.V2.Diamond
namespace MAIS.O4.V2.Symbolic
noncomputable section
open Diamond MvPolynomial
variable {ι S : Type} [CommRing S]
variable (p : ι → MvPolynomial ι S) (v : S →+* ℝ)
/-- Specialize the exact rational-parametric stationarity right-hand sides. -/
def specialized : ι → Poly ι := fun i => MvPolynomial.map v (p i)
end
end MAIS.O4.V2.Symbolic
namespace MAIS.O4.V2.Decision
noncomputable section
open Diamond MvPolynomial MAIS.PolynomialBranches
variable {ι J κ β : Type} (w : κ → Expr β)
/-- Rational polynomials in parameter variables. -/
abbrev K (κ : Type) := MvPolynomial κ ℚ
/-- Polynomials in chart variables with rational-parametric coefficients. -/
abbrev P (κ ι : Type) := MvPolynomial ι (K κ)
/-- Evaluate the coefficient parameters by the original expressions. -/
def setting (x : β → ℝ) : K κ →+* ℝ := (aeval (fun i => Expr.eval x (w i))).toRingHom
end
end MAIS.O4.V2.Decision
namespace MAIS.O4.V2.Cells
noncomputable section
open Decision
/-- Exact stationarity polynomial body and all branch guards. -/
structure Leaf (κ ι : Type) where
  body : P κ ι
  guards : List (P κ ι)
end
end MAIS.O4.V2.Cells
namespace MAIS.O4.V2.Assembly
noncomputable section
open Physical QR Decision Diamond Cells MvPolynomial MAIS.PolynomialBranches
variable {n m : ℕ}
/-- Parameter coordinates augmented by the positive perturbation variable. -/
abbrev β := Option Inputs
/-- Coefficient variables including the reciprocal normalizing monomial. -/
abbrev κ := Option β
/-- Power exponent in the finite coordinate ring. -/
def a (m : ℕ) := T m + 7
/-- Perturbation exponent of the leading regularizing term. -/
def b (m : ℕ) := 2*T m + 3
/-- Original rational-parametric coefficient expressions. -/
def weights (m : ℕ) : κ → Expr β
  | none => .inv (.polynomial (C ((a m : ℚ)+1) * X none ^ b m))
  | some i => .polynomial (X i)
/-- Specialization to the original real parameters and perturbation. -/
def atδ (q h y δ : ℝ) : β → ℝ := fun i => Option.elim i δ (input q h y)
/-- One guarded polynomial chart in the exact reduced coordinates. -/
abbrev Chart (n m : ℕ) := Leaf κ (Coord n m)
/-- Original normalized partial-derivative right-hand side. -/
def equation (c : Chart n m) (i : Coord n m) : P κ (Coord n m) :=
  C (X none) * pderiv i c.body
/-- Exact dimension of the actual chart coordinate algebra under the original degree bound. -/
theorem actual_size (hm : n ≤ m) (c : Chart n m) (hc : c.body.totalDegree ≤ T m+6)
    (q h y δ : ℝ) :
    Module.finrank ℝ (Poly (Coord n m) ⧸ relations (a m)
      (Symbolic.specialized (equation c) (setting (weights m) (atδ q h y δ)))) =
    (m*(m+3)+7)^(n*m - n*(n-1)/2+m) := by
  sorry
end
end MAIS.O4.V2.Assembly
namespace MAIS.O4.V2.Diamond
noncomputable section
open MvPolynomial Module
variable {ι : Type} {a : ℕ}
/-- Monomial exponent vectors. -/
abbrev Exps (ι : Type) := ι →₀ ℕ
/-- Every variable exponent is below the original pure-power bound. -/
def Small (a : ℕ) (v : Exps ι) := ∀ i, v i < a
/-- The monomials indexing the power basis. -/
abbrev Box (ι : Type) (a : ℕ) := {u : Exps ι // Small a u}
/-- The actual quotient classes of these monomials. -/
def classes (a : ℕ) (p : ι → Poly ι) (u : Box ι a) : Poly ι ⧸ relations a p :=
  Ideal.Quotient.mk (relations a p) (monomial u.val 1)
variable (p : ι → Poly ι) (hd : ∀ i, (p i).totalDegree < a)
/-- The original ordered monomial-class basis; only its proof obligations
are omitted on the statement side. -/
def basis (hd : ∀ i, (p i).totalDegree < a) : Basis (Box ι a) ℝ (Poly ι ⧸ relations a p) :=
  Basis.mk (v := classes a p) (by sorry) (by sorry)
/-- Equivalence between boxed monomials and coordinate-wise bounded exponents. -/
def boxEquiv [Fintype ι] : Box ι a ≃ (ι → Fin a) where
  toFun v i := ⟨v.val i,v.prop i⟩
  invFun v := ⟨Finsupp.equivFunOnFinite.symm (fun i => (v i).val),by
    intro i; simpa using (v i).isLt⟩
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
variable [Fintype ι]
/-- Exactly the original enumeration of the monomial basis.
The cardinality obligation is proof-only. -/
def ord (ι : Type) [Fintype ι] (a : ℕ) : Box ι a ≃ Fin (a ^ Fintype.card ι) :=
  boxEquiv.trans (Fintype.equivFinOfCardEq (by sorry))
/-- The same quotient basis, reindexed by its finite dimension. -/
def powerBasis : Basis (Fin (a ^ Fintype.card ι)) ℝ (Poly ι ⧸ relations a p) :=
  (basis p hd).reindex (ord ι a)
end
end MAIS.O4.V2.Diamond
namespace MAIS.SymmetricElimination
open Matrix QuadraticMap SignType
/-- Finite ordered pivot-entry search. -/
def indices (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map (i, ·)
/-- Common permutation moving the chosen pivot to index zero. -/
def movePivot {K : Type*} {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (i : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  A.submatrix (Equiv.swap 0 i) (Equiv.swap 0 i)
/-- Congruence adding one coordinate to another. -/
def addCoordinate {K : Type*} [CommRing K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (i j : Fin n) : Matrix (Fin n) (Fin n) K :=
  (transvection j i 1).transpose * A * transvection j i 1
/-- Deterministic choice of nonzero diagonal or off-diagonal pivot. -/
def pivotMatrix {K : Type*} [CommRing K] [DecidableEq K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    Option (Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
  match (List.finRange (n + 1)).find? (fun i => decide (A i i ≠ 0)) with
  | some i => some (movePivot A i)
  | none => ((indices (n + 1)).find? (fun ij => decide (A ij.1 ij.2 ≠ 0))).map
      fun (i, j) => movePivot (addCoordinate A i j) i
/-- Schur complement after removing the nonzero pivot. -/
def schurComplement {K : Type*} [Sub K] [Mul K] [Div K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0
/-- Exact symmetric-congruence signature algorithm, not a root-sampling oracle. -/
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
/-- Coefficient of the polynomial indicator of an exact sign. -/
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
/-- Weighted Hermite matrix in the original quotient basis. -/
def hermite (b : Basis κ ℝ A) (g : A) : Matrix κ κ ℝ :=
  fun i j => ∑ k, b.repr (g * b i * b j * b k) k
/-- The quotient algebra for the trace calculation. -/
abbrev Coord (I : Ideal (MvPolynomial ι ℝ)) := MvPolynomial ι ℝ ⧸ I
variable {J : Type} {d : ℕ} {I : Ideal (MvPolynomial ι ℝ)} [Fintype J] [DecidableEq J]
/-- Signature of the weighted Hermite form for a test polynomial. -/
def query (b : Basis (Fin d) ℝ (Coord I)) (g : MvPolynomial ι ℝ) : ℚ :=
  (matrixSignature (hermite b (Ideal.Quotient.mk I g)) : ℚ)
/-- The signed indicator count obtained by Hermite queries. -/
def count (b : Basis (Fin d) ℝ (Coord I)) (p : J → MvPolynomial ι ℝ)
    (s : J → SignType) : ℚ :=
  ∑ e : J → Fin 3, (∏ i, indicatorCoeff (s i) (e i)) *
      query b (∏ i, p i ^ (e i).val)
end
end MAIS.O4.V2.Trace
namespace MAIS.O4.V2.Pencil
noncomputable section
open Set MvPolynomial Diamond
/-- Original row denominator on the stationary scalar branch. -/
def H (b : ℝ) : ℝ := -b^5/960 + 43*b^3/192 + 41*b^2/64 + 307*b/1536 + 1/16
/-- Original scalar reconstruction cross expression. -/
def C (b : ℝ) : ℝ := b^5/1920 + b^4/128 - 7*b^3/384 + b^2/64 + 365*b/3072 + 211/3072
/-- Exact stationary scalar polynomial. -/
def N (b : ℝ) : ℝ := -64*b^9 - 576*b^8 + 19712*b^7 + 269760*b^6 + 450384*b^5 -
  745520*b^4 - 493120*b^3 - 1029000*b^2 - 1423805*b + 26515
/-- Explicit real degree-nine eliminant for the global front value. -/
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
/-- Normalized lower-degree tail of the original ninth-power equation. -/
def rhs (_ : Unit) : Poly Unit := MvPolynomial.C (1/64) *
  (MvPolynomial.C (-576)*X ()^8 + MvPolynomial.C 19712 * X ()^7 +
   MvPolynomial.C 269760 * X ()^6 + MvPolynomial.C 450384 * X ()^5 +
   MvPolynomial.C (-745520)*X ()^4 + MvPolynomial.C (-493120)*X ()^3 +
   MvPolynomial.C (-1029000)*X ()^2 + MvPolynomial.C (-1423805)*X () +
   MvPolynomial.C 26515)
/-- The lower-degree obligation used to construct the actual quotient
basis, with proof omitted on the statement side only. -/
theorem deg (i : Unit) : (rhs i).totalDegree < 9 := by
  sorry
/-- Denominator in the quotient coordinate algebra. -/
def HH : Poly Unit := MvPolynomial.C (-1/960)*X ()^5 + MvPolynomial.C (43/192)*X ()^3 +
    MvPolynomial.C (41/64)*X ()^2 + MvPolynomial.C (307/1536)*X () + MvPolynomial.C (1/16)
/-- Cross expression in the quotient coordinate algebra. -/
def CC : Poly Unit := MvPolynomial.C (1/1920)*X ()^5 + MvPolynomial.C (1/128)*X ()^4 +
    MvPolynomial.C (-7/384)*X ()^3 + MvPolynomial.C (1/64)*X ()^2 +
    MvPolynomial.C (365/3072)*X () + MvPolynomial.C (211/3072)
/-- Both strict original guard signs at the same scalar solution. -/
def tests (y : ℝ) : Bool → Poly Unit
  | false => X () * (MvPolynomial.C (1/2) - X ())
  | true => MvPolynomial.C (y-1/4) * HH + MvPolynomial.C 3 * CC ^ 2
/-- Signed count of roots satisfying both original strict guards. -/
def count (y : ℝ) : ℚ := Trace.count (powerBasis rhs deg) (tests y) (fun _ => 1)
/-- Exact rational-coefficient inverse of the denominator in the quotient. -/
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
/-- Original scalar face coordinate algebra. -/
abbrev Face : Type := Poly Unit ⧸ relations 9 rhs
/-- Quotient map to the scalar face algebra. -/
def project : Poly Unit →ₐ[ℝ] Face := Ideal.Quotient.mkₐ ℝ (relations 9 rhs)
/-- The same monomial basis reindexed by the known dimension nine. -/
def basis9 : Module.Basis (Fin 9) ℝ Face :=
  (powerBasis rhs deg).reindex (finCongr (by sorry))
/-- Matrix representation by multiplication on the face algebra. -/
def rep : Face →ₐ[ℝ] Matrix (Fin 9) (Fin 9) ℝ := Algebra.leftMulMatrix basis9
/-- Original pencil normalized by its actual denominator inverse. -/
def alpha := - project (tests 0 true) * project invH
/-- Characteristic polynomial of the genuine original quotient pencil. -/
def characteristic := (rep alpha).charpoly
section
variable {F : Type} [CommRing F] [Algebra ℝ F] {k : ℕ}
variable (r : F →ₐ[ℝ] Matrix (Fin k) (Fin k) ℝ)
/-- Determinant of the multiplication representation. -/
def volume (x : F) : ℝ := (r x).det
/-- Characteristic polynomial of a represented scalar element. -/
def linearChar (x : F) : Polynomial ℝ := (r x).charpoly
end
/-- All exact physical bracket, unique root, characteristic, determinant and signed count conditions. -/
def Certified (y : ℝ) : Prop :=
  (1985:ℝ)/86218 < y ∧ y < (3947:ℝ)/171437 ∧
  (E y = 0 ∧ ∀ t ∈ Icc ((1985:ℝ)/86218) ((3947:ℝ)/171437), E t = 0 → t = y) ∧
  characteristic.natDegree = 9 ∧ characteristic.eval y = 0 ∧
  volume rep (project HH) ≠ 0 ∧
  (∀ t, volume rep (project (tests t true)) = (linearChar rep alpha).eval t * volume rep (project HH)) ∧
  (∀ t : ℝ, count t = if y < t then 1 else 0) ∧
  count (1985/86218) = 0 ∧ count (3947/171437) = 1
/-- Exact original global example: three features, two dimensions, positive density q=1/4 and cap c=1/2. -/
theorem physical_certified :
    Certified (O4FirstCap.frontier 3 2 (3/4) (1/2)) := by
  sorry
end
end MAIS.O4.V2.Pencil
