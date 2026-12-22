module

public import AA_SmoothCylinder
public import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Linarith

/-! # Real winding via the complex-linear part of a matrix (Unitary §12.3)

No covering of a matrix group is used. For an orientation-preserving real
matrix the complex-linear part dominates the antilinear part. The error
in taking its argument under multiplication is strictly less than π/2.
The four errors on a period rectangle cannot change the winding by one.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealWinding
open Matrix Filter Set Complex
open Tangent (Mat)
open scoped Topology Real ComplexConjugate Matrix.Norms.Elementwise

def lin (A : Mat) := (A 0 0 + A 1 1 + I * (A 1 0 - A 0 1)) / 2
def anti (A : Mat) := (A 0 0 - A 1 1 + I * (A 1 0 + A 0 1)) / 2

def IsReal (A : Mat) : Prop := ∀ i j, conj (A i j) = A i j

structure Direct (A : Mat) : Prop where
  real : IsReal A
  pos : 0 < A.det.re

variable {A B C : Mat}

theorem IsReal.im (ha : IsReal A) (i j : Fin 2) : (A i j).im = 0 := by
  have h := congrArg Complex.im (ha i j)
  rw [Complex.conj_im] at h
  linarith

theorem Direct.dom (ha : Direct A) : ‖anti A‖ < ‖lin A‖ := by
  have he : ‖lin A‖^2 - ‖anti A‖^2 = A.det.re := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp [lin,anti,Complex.mul_re,Complex.mul_im,det_fin_two,ha.real.im]
    ring
  nlinarith [ha.pos,norm_nonneg (lin A)]

theorem Direct.ne (ha : Direct A) : lin A ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt ha.dom)

theorem lin_mul (A : Mat) (hb : IsReal B) :
    lin (A * B) = lin A * lin B + anti A * conj (anti B) := by
  unfold IsReal at hb
  simp [lin,anti,Matrix.mul_apply,Fin.sum_univ_two,hb,map_ofNat]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem log_exists {f : ℝ → ℂ} (hc : Continuous f) (hn : ∀ t, f t ≠ 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ ∀ t, exp (L t) = f t := by
  have h : IsSimplyConnected (univ : Set ℝ) := by
    let := (convex_univ (𝕜 := ℝ) (E := ℝ)).contractibleSpace Set.univ_nonempty
    exact inferInstanceAs (SimplyConnectedSpace (univ : Set ℝ))
  obtain ⟨L,hL,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp h isOpen_univ
    hc.continuousOn (by rintro ⟨x,-,hx⟩; exact hn x hx)
  exact ⟨L,continuousOn_univ.mp hL,fun t => he (mem_univ t)⟩

theorem log_const {f : ℝ → ℂ} (hc : Continuous f) {w : ℂ} (he : ∀ t, exp (f t) = w)
    (x y : ℝ) : f x = f y := by
  have h : f = fun _ => f y := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq hc continuous_const ?_ y rfl
    funext t
    exact Subtype.ext ((he t).trans (he y).symm)
  exact congrFun h x

@[fun_prop] theorem lin_cont : Continuous lin := by unfold lin; fun_prop

def ratio (A B : Mat) := lin (A * B) / (lin A * lin B)
def err (A B : Mat) := log (ratio A B)

theorem ratio_pos (ha : Direct A) (hb : Direct B) : 0 < (ratio A B).re := by
  have h : ‖ratio A B - 1‖ < 1 := by
    rw [ratio,lin_mul A hb.real,add_div,div_self (mul_ne_zero ha.ne hb.ne),
      add_sub_cancel_left,norm_div,norm_mul,norm_mul,norm_conj,
      div_lt_one (mul_pos (norm_pos_iff.mpr ha.ne) (norm_pos_iff.mpr hb.ne))]
    exact mul_lt_mul'' ha.dom hb.dom (norm_nonneg _) (norm_nonneg _)
  have hx := (abs_lt.mp ((abs_re_le_norm _).trans_lt h)).1
  rw [sub_re,one_re] at hx
  linarith

theorem err_lt (ha : Direct A) (hb : Direct B) : |(err A B).im| < π/2 := by
  rw [err, log_im]
  exact abs_arg_lt_pi_div_two_iff.mpr (.inl (ratio_pos ha hb))

theorem err_exp (ha : Direct A) (hb : Direct B) :
    exp (err A B) = lin (A * B) / (lin A * lin B) :=
  exp_log (show ratio A B ≠ 0 from fun h => by
    have := ratio_pos ha hb; rw [h,zero_re] at this; exact lt_irrefl _ this)

theorem err_cont {X Y : ℝ → Mat} (cx : Continuous X) (cy : Continuous Y)
    (hx : ∀ t, Direct (X t)) (hy : ∀ t, Direct (Y t)) :
    Continuous (fun t => err (X t) (Y t)) := by
  have hc : Continuous (fun t => ratio (X t) (Y t)) :=
    (lin_cont.comp (cx.mul cy)).div ((lin_cont.comp cx).mul (lin_cont.comp cy))
      (fun t => mul_ne_zero (hx t).ne (hy t).ne)
  exact hc.clog fun t => mem_slitPlane_iff.mpr (.inl (ratio_pos (hx t) (hy t)))

/-- For a nonvanishing complex loop, a periodic logarithm is precisely
the condition of zero winding. -/
def ZeroWind (h : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ L : ℝ → ℂ, Continuous L ∧ Function.Periodic L h ∧ ∀ x, exp (L x) = f x

variable {h : ℝ} {M N F : ℝ → Mat}

private theorem exp_solve {x y e m : ℂ} (hm : m ≠ 0)
    (he : exp e = exp x / (m * exp y)) : exp (x-y-e) = m := by
  rw [exp_sub,exp_sub,he]
  have hx := exp_ne_zero x
  have hy := exp_ne_zero y
  field_simp

private theorem small_diff {x y : ℂ} (hx : |x.im| < π/2) (hy : |y.im| < π/2) :
    -π < (x-y).im ∧ (x-y).im ≤ π := by
  rw [sub_im]
  obtain ⟨hx₁,hx₂⟩ := abs_lt.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_lt.mp hy
  constructor <;> linarith

private theorem exp_small {x y u v : ℂ}
    (hx : |x.im| < π/2) (hy : |y.im| < π/2)
    (hu : |u.im| < π/2) (hv : |v.im| < π/2)
    (he : exp (x-y-(u-v)) = 1) : x-y = u-v := by
  obtain ⟨hx₁,hx₂⟩ := small_diff hx hy
  obtain ⟨hu₁,hu₂⟩ := small_diff hu hv
  exact exp_inj_of_neg_pi_lt_of_le_pi hx₁ hx₂ hu₁ hu₂
    (exp_eq_exp_iff_exp_sub_eq_one.mpr he)

/-- The two edge relations on `F(x+y)`. Mixed differences of its
logarithm cancel, leaving only the four argument corrections. -/
theorem rectangle (cm : Continuous M) (cn : Continuous N) (cf : Continuous F)
    (hm : ∀ x, Direct (M x)) (hn : ∀ x, Direct (N x)) (hf : ∀ x, Direct (F x))
    (hl : ∀ x, F (x+h) = M x * F x) (hr : ∀ x, F (x+1) = F x * N x)
    (hp : Function.Periodic N h)
    (hM : ZeroWind 1 (fun x => lin (M x))) : ZeroWind h (fun x => lin (N x)) := by
  obtain ⟨b,cb,eb⟩ := log_exists (lin_cont.comp cf) (fun x => (hf x).ne)
  obtain ⟨m,cM,pm,em⟩ := hM
  let u x := err (M x) (F x)
  let v x := err (F x) (N x)
  let k x := b (x+h) - b x - u x - m x
  let n x := b (x+1) - b x - v x
  have cu : Continuous u := err_cont cm cf hm hf
  have cv : Continuous v := err_cont cf cn hf hn
  have ck : Continuous k := by unfold k; fun_prop
  have en (x) : exp (n x) = lin (N x) := by
    apply exp_solve (hn x).ne
    change exp (err (F x) (N x)) = _
    simp only [err_exp (hf x) (hn x),eb,Function.comp_apply,hr x,mul_comm (lin (N x))]
  have ek (x) : exp (k x) = 1 := by
    rw [show k x = b (x+h) - b x - u x - m x from rfl,exp_sub,em]
    apply (div_eq_one_iff_eq (hm x).ne).mpr
    apply exp_solve (hm x).ne
    change exp (err (M x) (F x)) = _
    simp only [err_exp (hm x) (hf x),eb,Function.comp_apply,hl x]
  refine ⟨n,by unfold n; fun_prop,?_,en⟩
  intro x
  have hmix : n (x+h) - n x = u (x+1) - v (x+h) - (u x - v x) := by
    have h₀ := log_const ck ek (x+1) x
    unfold k at h₀
    rw [pm x,add_right_comm x 1 h] at h₀
    unfold n
    linear_combination h₀
  have he : exp (n (x+h) - n x) = 1 := by
    rw [exp_sub,en,en,hp x,div_self (hn x).ne]
  rw [hmix] at he
  exact sub_eq_zero.mp (hmix.trans (sub_eq_zero.mpr (exp_small
    (err_lt (hm _) (hf _)) (err_lt (hf _) (hn _))
    (err_lt (hm _) (hf _)) (err_lt (hf _) (hn _)) he)))

/-! ## Detecting the winding of a half-period reflection -/

theorem IsReal.sub (ha : IsReal A) (hb : IsReal B) : IsReal (A-B) := by
  intro i j
  rw [Matrix.sub_apply,map_sub,ha i j,hb i j]

theorem IsReal.add_real (ha : IsReal A) (hb : IsReal B) (t : ℝ) :
    IsReal (A + (t : ℂ) • B) := by
  intro i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul,Complex.conj_ofReal,
    ha i j,hb i j]

theorem lin_add (A B : Mat) (t : ℂ) : lin (A+t • B) = lin A + t * lin B := by
  simp only [lin,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem lin_neg (A : Mat) : lin (-A) = -lin A := by
  simp only [lin,Matrix.neg_apply]
  ring

/-- Two equal determinant values at opposite points determine the
quadratic along the line through their midpoint. -/
theorem det_add (hd : ((2 : ℂ) • B - A).det = A.det) (t : ℂ) :
    (A+t • B).det = A.det + (2*t+t^2)*B.det := by
  simp only [det_fin_two,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at hd ⊢
  linear_combination -(t/2) * hd

theorem det_sub (hd : ((2 : ℂ) • B - A).det = A.det) :
    (A-B).det = A.det - B.det := by
  have he := det_add hd (-1)
  norm_num [sub_eq_add_neg] at he ⊢
  exact he

theorem Direct.ray (ha : Direct A) (hb : Direct B)
    (hd : ((2 : ℂ) • B - A).det = A.det) {t : ℝ} (ht : 0 ≤ t) :
    Direct (A + (t : ℂ) • B) := by
  refine ⟨ha.real.add_real hb.real t,?_⟩
  rw [det_add hd,show 2*(t : ℂ) + (t : ℂ)^2 = ((2*t+t^2 : ℝ) : ℂ) by push_cast; rfl,
    add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact add_pos_of_pos_of_nonneg ha.pos (mul_nonneg (by positivity) hb.pos.le)

/-- The segment from the midpoint to A stays invertible. Therefore
the linear parts cannot lie on opposite rays. -/
theorem Direct.slit (ha : Direct A) (hb : Direct B)
    (hd : ((2 : ℂ) • B - A).det = A.det) : lin A / lin B ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! h
  let t := -(lin A / lin B).re
  have ht : 0 ≤ t := neg_nonneg.mpr h.1
  have he : lin A / lin B = -(t : ℂ) := by
    apply Complex.ext <;> simp [t,h.2]
  apply (ha.ray hb hd ht).ne
  rw [lin_add,(div_eq_iff hb.ne).mp he,neg_mul,neg_add_cancel]

def Half (h : ℝ) (A : Mat) (F : ℝ → Mat) : Prop :=
  ∀ x, F (x+h/2) = (2 : ℂ) • A - F x

theorem Half.periodic (hx : Half h A F) : Function.Periodic F h := by
  intro x
  rw [show x+h = x+h/2+h/2 by ring,hx _,hx _,sub_sub_cancel]

theorem Half.det (hx : Half h A F) (hd : ∀ x, (F x).det = 1) (x : ℝ) :
    ((2 : ℂ) • A - F x).det = (F x).det := by rw [← hx x,hd,hd]

theorem Half.anti (hx : Half h A F) (x : ℝ) :
    F (x+h/2) - A = -(F x - A) := by
  rw [hx x,two_smul]
  abel

theorem zero_wind_ratio {G : ℝ → Mat}
    (cf : Continuous F) (cg : Continuous G) (pf : Function.Periodic F h)
    (pg : Function.Periodic G h) (hf : ∀ x, Direct (F x)) (hg : ∀ x, Direct (G x))
    (hd : ∀ x, ((2 : ℂ) • G x - F x).det = (F x).det) :
    ZeroWind h (fun x => lin (F x)) ↔ ZeroWind h (fun x => lin (G x)) := by
  let q (x : ℝ) := log (lin (F x) / lin (G x))
  have cq : Continuous q :=
    ((lin_cont.comp cf).div (lin_cont.comp cg) (fun x => (hg x).ne)).clog
      (fun x => (hf x).slit (hg x) (hd x))
  have pq : Function.Periodic q h := by
    intro x
    unfold q
    rw [pf x,pg x]
  have eq (x : ℝ) : exp (q x) = lin (F x) / lin (G x) :=
    exp_log (div_ne_zero (hf x).ne (hg x).ne)
  constructor
  · rintro ⟨L,cL,pL,eL⟩
    refine ⟨fun x => L x - q x,cL.sub cq,fun x => by simp only [pL x,pq x],fun x => ?_⟩
    rw [exp_sub,eL x,eq x,div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ (hf x).ne]
  · rintro ⟨L,cL,pL,eL⟩
    refine ⟨fun x => q x + L x,cq.add cL,fun x => by simp only [pL x,pq x],fun x => ?_⟩
    rw [exp_add,eq x,eL x,div_mul_cancel₀ _ (hg x).ne]

theorem wind_of_center (cf : Continuous F) (hf : ∀ x, Direct (F x))
    (hd : ∀ x, (F x).det = 1) (hx : Half h A F) (ha : Direct A) :
    ZeroWind h (fun x => lin (F x)) := by
  apply (zero_wind_ratio (G := fun _ => A) cf continuous_const hx.periodic
    (fun _ => rfl) hf (fun _ => ha) (hx.det hd)).mpr
  exact ⟨fun _ => log (lin A),continuous_const,fun _ => rfl,fun _ => exp_log ha.ne⟩

theorem not_zero_wind_anti {f : ℝ → ℂ} (ha : ∀ x, f (x+h/2) = -f x) :
    ¬ ZeroWind h f := by
  rintro ⟨L,cL,pL,eL⟩
  let d x := L (x+h/2) - L x
  have cd : Continuous d := by unfold d; fun_prop
  have ed (x : ℝ) : exp (d x) = -1 := by
    have hn : f x ≠ 0 := (eL x) ▸ exp_ne_zero _
    rw [show d x = _ from rfl,exp_sub,eL,eL,ha,neg_div,div_self hn]
  have hc := log_const cd ed (h/2) 0
  unfold d at hc
  have hp : L h = L 0 := by simpa using pL 0
  rw [add_halves,hp,zero_add] at hc
  have hz : d 0 = 0 := by
    unfold d
    rw [zero_add]
    linear_combination -hc/2
  have hx := ed 0
  rw [hz,exp_zero] at hx
  norm_num at hx

theorem det_of_zero_wind (cf : Continuous F) (hf : ∀ x, Direct (F x))
    (hd : ∀ x, (F x).det = 1) (hx : Half h A F) (ha : IsReal A)
    (hw : ZeroWind h (fun x => lin (F x))) : 1 ≤ A.det.re := by
  by_contra! hsmall
  let G x := F x - A
  have hg (x) : Direct (G x) := by
    refine ⟨(hf x).real.sub ha,?_⟩
    rw [show G x = F x - A by rfl,det_sub (hx.det hd x),hd,sub_re,one_re]
    exact sub_pos.mpr hsmall
  have cg : Continuous G := cf.sub continuous_const
  have pg : Function.Periodic G h := by intro x; unfold G; rw [hx.periodic x]
  have hdet (x) : ((2 : ℂ) • G x - F x).det = (F x).det := by
    have he : (2 : ℂ) • G x - F x = -F (x+h/2) := by
      unfold G
      rw [hx x,two_smul,two_smul]
      abel
    rw [he,det_neg,hd,hd]
    norm_num
  have hw' := (zero_wind_ratio cf cg hx.periodic pg hf hg hdet).mp hw
  refine not_zero_wind_anti (h := h) (f := fun x => lin (G x)) ?_ hw'
  intro x
  simp only [G,hx.anti,lin_neg]

theorem direct_of_det_one (hr : IsReal A) (hd : A.det = 1) : Direct A :=
  ⟨hr,by rw [hd,one_re]; exact one_pos⟩

/-- A transfer with positive determinant at its midpoint forces the
opposite transfer to have midpoint determinant at least one. This works
for any real shift, without an irrationality hypothesis. -/
theorem center_det_ge_one (cm : Continuous M) (cn : Continuous N) (cf : Continuous F)
    (rm : ∀ x i j, conj (M x i j) = M x i j)
    (rn : ∀ x i j, conj (N x i j) = N x i j)
    (rf : ∀ x i j, conj (F x i j) = F x i j)
    (ra : ∀ i j, conj (A i j) = A i j)
    (rc : ∀ i j, conj (C i j) = C i j)
    (dm : ∀ x, (M x).det = 1) (dn : ∀ x, (N x).det = 1) (df : ∀ x, (F x).det = 1)
    (hm : ∀ x, M (x+1/2) = (2 : ℂ) • A - M x)
    (hn : ∀ x, N (x+h/2) = (2 : ℂ) • C - N x)
    (hl : ∀ x, F (x+h) = M x * F x) (hr : ∀ x, F (x+1) = F x * N x)
    (ha : 0 < A.det.re) : 1 ≤ C.det.re := by
  have hM (x) := direct_of_det_one (rm x) (dm x)
  have hN (x) := direct_of_det_one (rn x) (dn x)
  have hF (x) := direct_of_det_one (rf x) (df x)
  have h₀ : ZeroWind 1 (fun x => lin (M x)) :=
    wind_of_center cm hM dm hm ⟨ra,ha⟩
  have h₁ : ZeroWind h (fun x => lin (N x)) :=
    rectangle cm cn cf hM hN hF hl hr (Half.periodic hn) h₀
  exact det_of_zero_wind cn hN dn hn rc h₁

end CriticalAMO.RealWinding
