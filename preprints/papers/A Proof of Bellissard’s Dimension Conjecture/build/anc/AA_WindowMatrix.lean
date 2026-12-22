module

public import AA_WindowFamily
public import AA_WindowAnchors

/-! # Reconstruction of anchored matrices from two interpolated rows -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Galerkin.Companion
open HalfShift HalfShift.Chart AntiDecay RealUpper Monodromy Set
open Tangent (Mat)
open scoped Matrix.Norms.Elementwise

variable {h δ M : ℝ} {l y : ℂ} {S : Set Params} {γ : ℂ → Params} {z : ℂ}

theorem gauge_hol (hγ : Differentiable ℂ γ)
    (hn : (upper l (γ z)).val h (y + pt 0 h) ≠ 0) :
    AnalyticAt ℂ (fun t => gauge (upper l (γ t)) (lower l (γ t)) h y) z ∧
    AnalyticAt ℂ (fun t => gaugeInv (upper l (γ t)) (lower l (γ t)) h 0) z := by
  have ha (u : ℂ) : AnalyticAt ℂ (fun t => (upper l (γ t)).val h u) z :=
    ((upper_diff h l u).comp hγ).analyticAt z
  have hb (u : ℂ) : AnalyticAt ℂ (fun t => (lower l (γ t)).val h u) z :=
    ((lower_diff h l u).comp hγ).analyticAt z
  have hi := (ha (y+pt 0 h)).inv (by exact hn)
  constructor
  · refine (analyticAt_pi_iff (f := fun i t => gauge (upper l (γ t))
      (lower l (γ t)) h y i)).mpr fun i =>
      (analyticAt_pi_iff (f := fun j t => gauge (upper l (γ t))
        (lower l (γ t)) h y i j)).mpr fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [gauge,div_eq_mul_inv]
    all_goals first | exact analyticAt_const | exact (hb _).mul hi | exact hi.neg
  · refine (analyticAt_pi_iff (f := fun i t => gaugeInv (upper l (γ t))
      (lower l (γ t)) h 0 i)).mpr fun i =>
      (analyticAt_pi_iff (f := fun j t => gaugeInv (upper l (γ t))
        (lower l (γ t)) h 0 i j)).mpr fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [gaugeInv]
    all_goals first | exact analyticAt_const | exact hb _ | exact (ha _).neg

theorem reconstruct_hol {f : Params → Fin 2 → ℂ → ℂ}
    (hγ : Differentiable ℂ γ)
    (hn : (upper l (γ z)).val h (y + pt 0 h) ≠ 0)
    (hf : ∀ i j, AnalyticAt ℂ (fun t => rows h (f (γ t)) y i j) z) :
    AnalyticAt ℂ (fun t => reconstruct h l (upper l (γ t)) (lower l (γ t)) (f (γ t)) y) z := by
  obtain ⟨hg,hg'⟩ := gauge_hol hγ hn
  have hr : AnalyticAt ℂ (fun t => rows h (f (γ t)) y) z :=
    (analyticAt_pi_iff (f := fun i t => rows h (f (γ t)) y i)).mpr fun i =>
      (analyticAt_pi_iff (f := fun j t => rows h (f (γ t)) y i j)).mpr (hf i)
  have hd : AnalyticAt ℂ (fun _ => divisor h y) z := analyticAt_const
  exact hd.smul (analytic_matrix_mul
    (analytic_matrix_mul (analytic_matrix_mul (analytic_matrix_mul analyticAt_const hg)
      hr) hg') analyticAt_const)

def costed (h C : ℝ) (l : ℂ) (w : Params) := ∀ y : ℂ, |y.re| ≤ h →
  |y.im - -(h/2)| ≤ h/4 → ∀ f : Fin 2 → ℂ → ℂ,
    ‖reconstruct h l (upper l w) (lower l w) f y‖ ≤ C * (h * ‖rows h f y‖)

variable {J : Type*} {C : ℝ} {p : J → Point}
  {c : ∀ i, Construction h (p i).e (p i).s (p i).k} {W : J → ℂ → Mat}

def solves (l : ℂ) (p : J → Point)
    (c : ∀ i, Construction h (p i).e (p i).s (p i).k) (W : J → ℂ → Mat) :=
  ∀ i τ, Side h τ → ∀ j, ∃ u, Regularized h τ (b h l (p i).params)
    (E h l (p i).params) (scalarRow (c i) (W i) l j) u j

theorem anchors (hS : IsOpen S) (hh : 0 < h) (hs : h < 1/8)
    (hδ : 0 < δ) (hw : ∀ w ∈ S, good h δ l w) (hm : ∀ w ∈ S, ‖w.1‖ ≤ M)
    (hC : 0 ≤ C) (hc : ∀ w ∈ S, costed h C l w)
    (hp : ∀ i, (p i).params ∈ S) (ho : ∀ i, Ordinary (c i) (W i))
    (hr : solves l p c W) :
    WindowAnchors h S (C * rowCap δ M) p c W := by
  classical
  intro y hx hy₀ hy₁
  let y' := y + pt 0 h
  have hy : |y.im - -(h/2)| ≤ h/4 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hy' : |y'.im - h/2| ≤ h/4 := by
    rw [show y' = _ from rfl,Complex.add_im,pt_im,abs_le]
    constructor <;> linarith
  have hne : y' ≠ y := by
    intro he
    have hh' := congrArg Complex.im he
    simp [y'] at hh'
    exact hh.ne' hh'
  let v := fun i j => scalarRow (c i) (W i) l j
  choose F hF hF' hFa using fun j => sample (j := j) (f := fun i => v i j)
    hS hh hs (.inl rfl) hδ hw hm hp (fun i => hr i _ (.inl rfl) j) hy
  choose G hG hG' hGa using fun j => sample (j := j) (f := fun i => v i j)
    hS hh hs (.inr rfl) hδ hw hm hp (fun i => hr i _ (.inr rfl) j) hy'
  let f := fun (w : Params) (j : Fin 2) (z : ℂ) => if z = y then F j w else G j w
  refine ⟨fun w => reconstruct h l (upper l w) (lower l w) (f w) y,?_,?_,?_⟩
  · intro γ hγ z hz
    apply reconstruct_hol hγ
    · exact Window.denom (hw _ hz) hh (by linarith) (by linarith)
    intro i j
    change AnalyticAt ℂ (fun t => f (γ t) j (if i = 0 then y else y')) z
    by_cases hi : i = 0
    · simp only [hi,ite_true,f]
      exact hFa j γ hγ z hz
    simp only [hi,ite_false,f,hne]
    exact hGa j γ hγ z hz
  · intro w hw'
    apply (hc w hw' y hx hy (f w)).trans
    refine mul_le_mul_of_nonneg_left (rows_bound hh ?_ ?_) hC
    · intro j; simpa [f] using hF j w hw'
    intro j
    change h * ‖f w j y'‖ ≤ _
    simpa [f,hne] using hG j w hw'
  intro i
  rw [(window_recover (l := l) (c i) (ho i) hh (p i).surface (hw _ (hp i)) hy).1]
  have he : rows h (f (p i).params) y = rows h (v i) y := by
    ext a j
    change f (p i).params j (if a = 0 then y else y') = v i j (if a = 0 then y else y')
    split <;> simp [f,hne,hF',hG']
  dsimp only [reconstruct]
  rw [he]
  rfl

end CriticalAMO.Galerkin.Companion
