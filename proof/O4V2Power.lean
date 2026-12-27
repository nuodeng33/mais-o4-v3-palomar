module

public import O4StatementCore
public import O4V2TraceAndCount
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Order

@[expose] public section

/-! The uniform pure-power normal-form theorem for the stationary system.
No assumption that roots are distinct or that the parameters are generic.
The only input is the strict total-degree decrease for each power rewrite.
-/

open scoped BigOperators Classical
open MvPolynomial
namespace MAIS.O4.V2.Diamond
noncomputable section
variable {ι : Type} {a : ℕ}


variable (p : ι → Poly ι) (hd : ∀ i, (p i).totalDegree < a)











#print axioms normal
end
end MAIS.O4.V2.Diamond

open scoped BigOperators Classical
open MvPolynomial Module
namespace MAIS.O4.V2.Diamond
noncomputable section
variable {ι : Type} {a : ℕ}
variable (p : ι → Poly ι) (hd : ∀ i, (p i).totalDegree < a)














#print axioms independent
#print axioms spanning
#print axioms basis
end
end MAIS.O4.V2.Diamond

/-! O4 v2 §5.2–3 connection: pure power equations with lower-degree RHS
    give a sign-pattern count on one common tuple, no separability assumption. -/
open scoped BigOperators Classical
open MvPolynomial Module SignType
namespace MAIS.O4.V2.Diamond
noncomputable section
variable {ι J : Type} {a : ℕ}
variable (p : ι → Poly ι) (hd : ∀ i, (p i).totalDegree < a)


variable [Fintype ι]



include hd in
theorem dimension : Module.finrank ℝ (Poly ι ⧸ relations a p) = a ^ Fintype.card ι := by
  rw [Module.finrank_eq_card_basis (powerBasis p hd),Fintype.card_fin]

variable [Fintype J] [DecidableEq J]

theorem joint (g : J → Poly ι) (ok : (J → SignType) → Prop) :
    (∃ x : ι → ℝ, (∀ i, x i ^ a = aeval x (p i)) ∧ ok (Trace.pattern g x)) ↔
    ∃ s, ok s ∧ 0 < Trace.count (powerBasis p hd) g s := by
  simp_rw [← system_iff p a]
  exact Trace.feasible (powerBasis p hd) g ok

#print axioms dimension
#print axioms joint
end
end MAIS.O4.V2.Diamond

/-! The formal matrix entries coincide with the sum of normal-form
  coefficients, not just a classically chosen diagonalization. -/
open scoped BigOperators Classical
open MvPolynomial Module
namespace MAIS.O4.V2.Diamond
noncomputable section
variable {ι : Type} {a : ℕ}
variable (p : ι → Poly ι) (hd : ∀ i, (p i).totalDegree < a)

def normalMap : (Poly ι ⧸ relations a p) →ₗ[ℝ] Poly ι :=
  ((relations a p).restrictScalars ℝ).liftQ (reduction p hd) (fun _ h => kills p hd h)

theorem coord_eq (r : Poly ι) (k : Box ι a) :
    (basis p hd).repr (Ideal.Quotient.mk (relations a p) r) k =
      coeff k.val (reduction p hd r) := by
  let f := (Finsupp.lapply k).comp (basis p hd).repr.toLinearMap
  let g := (lcoeff ℝ k.val).comp (normalMap p hd)
  have he : f = g := by
    apply (basis p hd).ext
    intro j
    change (basis p hd).repr (basis p hd j) k =
      coeff k.val (normalMap p hd (basis p hd j))
    rw [Basis.repr_self]
    rw [basis,Basis.mk_apply]
    change Finsupp.single j (1:ℝ) k = coeff k.val (reduction p hd (monomial j.val 1))
    rw [red_one,nf,dif_pos j.prop,coeff,coeff_monomial,Finsupp.single_apply]
    simp [Subtype.ext_iff,eq_comm]
  exact DFunLike.congr_fun he (Ideal.Quotient.mk (relations a p) r)

variable [Fintype ι]
abbrev Index (ι : Type) [Fintype ι] (a : ℕ) := Fin (a ^ Fintype.card ι)

def exponent (j : Index ι a) : Exps ι := ((ord ι a).symm j).val

theorem hermite_entry (g : Poly ι) (i j : Index ι a) :
    Trace.hermite (powerBasis p hd) (Ideal.Quotient.mk (relations a p) g) i j =
    ∑ k : Index ι a, coeff (exponent k) (reduction p hd (g *
      monomial (exponent i + exponent j + exponent k) 1)) := by
  apply Finset.sum_congr rfl
  intro k _
  have hb (v : Index ι a) : powerBasis p hd v =
      Ideal.Quotient.mk (relations a p) (monomial (exponent v) 1) := by
    rw [powerBasis,Basis.reindex_apply,basis,Basis.mk_apply]
    rfl
  rw [hb i,hb j,hb k,← map_mul,← map_mul,← map_mul,powerBasis,
    Basis.repr_reindex_apply,coord_eq, mul_assoc,mul_assoc g,← mul_assoc (monomial _ _),
    monomial_mul,monomial_mul,one_mul,one_mul]
  rfl

#print axioms coord_eq
#print axioms hermite_entry
end
end MAIS.O4.V2.Diamond
