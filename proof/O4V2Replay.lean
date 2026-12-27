module

public import O4StatementCore
public import O4V2Pencil

@[expose] public section

/-! Exact replay of the two signed trace counts on the degree-nine quotient.
 Here matrix signatures really are evaluated mathematically: no imported
 external result for any root or sign count enters the kernel proof. -/
open Set MvPolynomial
open scoped Classical
namespace MAIS.O4.V2.Pencil
noncomputable section
open Diamond



theorem order : Module.finrank ℝ (Poly Unit ⧸ relations 9 rhs) = 9 := by
  simpa using dimension rhs deg

theorem root (x : Unit → ℝ) :
    (∀ g ∈ relations 9 rhs, aeval x g = 0) ↔ N (x ()) = 0 := by
  rw [system_iff]
  simp only [Algebra.algebraMap_self_apply, rhs, map_mul, map_add, map_pow, aeval_C, aeval_X, N]
  constructor
  · intro h; linarith only [h ()]
  · intro h i; cases i; linarith only [h]




theorem signs (y : ℝ) (x : Unit → ℝ) :
    Trace.pattern (tests y) x = (fun _ => (1:SignType)) ↔
      x () ∈ Ioo (0:ℝ) (1/2) ∧ 0 < (y-1/4)*H (x ()) + 3*C (x ())^2 := by
  have eH : aeval x HH = H (x ()) := by simp [HH,H]; ring
  have eC : aeval x CC = C (x ()) := by simp [CC,C]; ring
  rw [funext_iff]
  simp only [Bool.forall_bool,Trace.pattern,tests,map_mul,map_sub,map_add,map_pow,aeval_X,
    aeval_C,eH,eC,sign_eq_one_iff,Algebra.algebraMap_self_apply]
  rw [mul_pos_iff,sub_pos]
  simp only [mem_Ioo]
  have h : ¬ (x () < 0 ∧ (1:ℝ)/2 - x () < 0) := by rintro ⟨h,h'⟩; linarith
  simp only [h,or_false]


theorem exact_count {b : ℝ} (hb : b ∈ Ioo (0:ℝ) (1/2)) (hn : N b = 0) (y : ℝ) :
    count y = if 1/4 - 3*C b^2/H b < y then 1 else 0 := by
  classical
  have hb' : b ∈ Icc (0:ℝ) (1/2) := Ioo_subset_Icc_self hb
  have hh : 0 < H b := by linarith only [(bracket hb' hn).2.1]
  have hm : 0 < (y-1/4)*H b + 3*C b^2 ↔ 1/4 - 3*C b^2/H b < y := by
    rw [sub_lt_comm,lt_div_iff₀ hh]
    constructor <;> intro h <;> linarith only [h]
  obtain ⟨rs,hr,hc⟩ := Trace.counts (powerBasis rhs deg) (tests y)
  have ha (x : Unit → ℝ) : x ∈ rs.filter (fun x => Trace.pattern (tests y) x = (fun _ => 1)) ↔
      x = (fun _ => b) ∧ 1/4 - 3*C b^2/H b < y := by
    rw [Finset.mem_filter,hr,root,signs]
    constructor
    · rintro ⟨hnx,hx,ht⟩
      have hxb := monoN.injOn (Ioo_subset_Icc_self hx) hb' (hnx.trans hn.symm)
      rw [hxb] at ht
      exact ⟨by funext i; cases i; exact hxb,hm.mp ht⟩
    · rintro ⟨rfl,h⟩
      exact ⟨hn,hb,hm.mpr h⟩
  unfold count
  rw [hc]
  split_ifs with h
  · have e : rs.filter (fun x => Trace.pattern (tests y) x = (fun _ => 1)) =
        {(fun _ => b)} := by ext; simp only [ha,h,and_true,Finset.mem_singleton]
    rw [e]; norm_num
  · have e : rs.filter (fun x => Trace.pattern (tests y) x = (fun _ => 1)) = ∅ := by
      ext x; rw [ha]; exact iff_of_false (fun t => h t.2) (Finset.notMem_empty _)
    rw [e]; norm_num

theorem replay : count (1985/86218) = 0 ∧ count (3947/171437) = 1 := by
  obtain ⟨b,hl,hu,hn⟩ := center
  have hb : b ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith,by linarith⟩
  obtain ⟨h1,h2⟩ := envelope (Ioo_subset_Icc_self hb) hn
  rw [exact_count hb hn,exact_count hb hn,if_neg (not_lt_of_gt h1),if_pos h2]
  exact ⟨rfl,rfl⟩

#print axioms order
#print axioms replay
end
end MAIS.O4.V2.Pencil
