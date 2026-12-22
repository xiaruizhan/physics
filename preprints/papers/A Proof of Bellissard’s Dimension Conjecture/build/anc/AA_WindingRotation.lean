module

public import AA_WindingProduct
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Homogenizing the averaged logarithmic displacement -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealWinding.Loop
open Filter Set
open scoped Topology Real

variable (M : Loop) (h : ℝ)

theorem multiple (m n : ℕ) :
    |M.avg h (m*n) - m * M.avg h n| ≤ m * (π/2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨a,b⟩ := abs_le.mp ih
    obtain ⟨c,d⟩ := abs_le.mp (M.defect h (m*n) n)
    rw [Nat.succ_mul,Nat.cast_succ]
    apply abs_le.mpr
    constructor <;> linarith

theorem compare {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (M.avg h m - π/2)/m ≤ (M.avg h n + π/2)/n := by
  have hl := (abs_le.mp (M.multiple h n m)).1
  have hu := (abs_le.mp (M.multiple h m n)).2
  rw [Nat.mul_comm n m] at hl
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The rotation in radians for the logarithm chosen in `M`. -/
def U : ℝ := sInf ((fun n : ℕ => (M.avg h n + π/2)/n) '' Ioi 0)

theorem approx (n : ℕ) : |M.avg h n - n*M.U h| ≤ π/2 := by
  by_cases hn : n = 0
  · simp [hn]; positivity
  have hn' := Nat.pos_of_ne_zero hn
  have hl : (M.avg h n - π/2)/n ≤ M.U h := by
    apply le_csInf ((nonempty_Ioi : (Ioi (0:ℕ)).Nonempty).image _)
    rintro _ ⟨m,hm,rfl⟩
    exact M.compare h hn' hm
  have hu : M.U h ≤ (M.avg h n + π/2)/n := by
    refine csInf_le ⟨(M.avg h n - π/2)/n,?_⟩ ⟨n,hn',rfl⟩
    rintro _ ⟨m,hm,rfl⟩
    exact M.compare h hn' hm
  rw [div_le_iff₀ (by positivity)] at hl
  rw [le_div_iff₀ (by positivity)] at hu
  apply abs_le.mpr
  constructor <;> linarith

theorem approx_div {n : ℕ} (hn : 0 < n) :
    dist (M.U h) (M.avg h n / n) ≤ (π/2)/n := by
  rw [dist_comm,Real.dist_eq,div_sub' (by positivity : (n:ℝ) ≠ 0),abs_div,
    abs_of_pos (by positivity : (0:ℝ)<n)]
  exact div_le_div_of_nonneg_right (M.approx h n) (by positivity)

theorem uniform {X : Type*} (P : X → Loop) (d : X → ℝ) :
    TendstoUniformly (fun n x => (P x).avg (d x) n / n)
      (fun x => (P x).U (d x)) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (π/2)).eventually_lt_const hε,
    eventually_gt_atTop (0:ℕ)] with n hn hp x
  exact ((P x).approx_div (d x) hp).trans_lt hn

theorem limit : Tendsto (fun n => M.avg h n / n) atTop (𝓝 (M.U h)) :=
  (uniform (fun _ : Unit => M) (fun _ => h)).tendsto_at ()

theorem continuous_U {X : Type*} [TopologicalSpace X] {P : X → Loop} {d : X → ℝ}
    (cd : Continuous d) (ca : Continuous (fun x : X × ℝ => (P x.1 x.2).A))
    (cl : Continuous (fun x : X × ℝ => (P x.1 x.2).l)) :
    Continuous (fun x => (P x).U (d x)) := by
  apply (uniform P d).continuous
  exact (Eventually.of_forall fun n => (avg_cont cd ca cl n).div_const _).frequently

end CriticalAMO.RealWinding.Loop
