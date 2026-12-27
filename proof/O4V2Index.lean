module

public import O4StatementCore
public import MAISO4Main
public import O4V2Search
public import O4V2Choose
public import O4V2PencilRow
public import O4V2Matrix
public import O4V2Eliminant

@[expose] public section

/-! Author's internal integration target.
The theorem `physical` packages the arithmetic **if** the first-cap global
equivalence has been proved. It is not itself the geometric comparison.
The numbered results on the original problem do not use this equivalence. -/
open Set
namespace MAIS.O4.V2.Pencil
noncomputable section


theorem certify {b : ℝ} (hb : b ∈ Icc (0:ℝ) (1/2)) (hn : N b = 0) :
    Certified (1/4 - 3*C b^2 / H b) := by
  obtain ⟨hl,hu,he,huniq⟩ := isolation hb hn
  have hh : H b ≠ 0 := by linarith only [(bracket hb hn).2.1]
  obtain ⟨h₀,h₁⟩ := narrow hb hn
  have hi : b ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith, by linarith⟩
  exact ⟨hl,hu,⟨he,huniq⟩,degree,selected hn hh,nondeg,determinant,exact_count hi hn,replay⟩

theorem physical {b : ℝ} (hb : b ∈ Icc (0:ℝ) (1/2)) (hn : N b = 0)
    (hP : O4FirstCap.frontier 3 2 (3/4) (1/2) = 1/4 - 3 * C b ^ 2 / H b) :
    Certified (O4FirstCap.frontier 3 2 (3/4) (1/2)) := hP.symm ▸ certify hb hn

end
end MAIS.O4.V2.Pencil

#print axioms MAIS.O4.Rank.theorem1
#print axioms MAIS.O4.Rank.proposition2
#print axioms MAIS.O4.Dense.dense_side
#print axioms MAIS.O4.Select.selector
#print axioms MAIS.O4.Endpoint.no_finite_partition
#print axioms MAIS.O4.V2.Assembly.correct
#print axioms MAIS.O4.V2.Assembly.theorem3
#print axioms MAIS.O4.V2.Assembly.actual_size
#print axioms MAIS.O4.V2.Assembly.scale
#print axioms MAIS.O4.V2.Exact.effective
#print axioms MAIS.O4.V2.Recover.recover
#print axioms MAIS.O4.V2.Recover.ordered_coordinate
#print axioms MAIS.O4.V2.Pencil.row
#print axioms MAIS.O4.V2.Pencil.certify
#print axioms MAIS.O4.V2.Pencil.physical
