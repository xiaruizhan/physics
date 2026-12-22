module

public import AA_CenterFlux
public import AA_BoundedState

/-! # From rational center traces to the full-line critical spectrum -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Chambers
open Matrix Periodic RotationJet Harper
open Tangent (Mat c0 p0 q0)
open Real
open Filter Topology

variable {q : ℕ} {r E : ℝ}

theorem period_frame {M : ℕ → Mat} (hp : ∀ n, M (n+q) = M n)
    (hd : (leftProduct M q).det = 1) (ht : (leftProduct M q).trace = 0) :
    leftProduct M (4*q) = 1 := by
  have h (n : ℕ) : leftProduct M (n+q) = leftProduct M n * leftProduct M q := by
    induction n with
    | zero => simp [leftProduct]
    | succ n ih => rw [Nat.succ_add, leftProduct, hp, ih, leftProduct, Matrix.mul_assoc]
  have he := neg_square hd ht
  rw [show 4*q = q+q+q+q by omega, h, h, h, he, Matrix.mul_assoc, he, neg_mul_neg, one_mul]

def representative (N : ℕ) (i : ℤ) : ℕ := (i % (N:ℤ)).toNat

theorem representative_lt {N : ℕ} (hN : 0 < N) (i : ℤ) : representative N i < N := by
  unfold representative
  have := Int.emod_lt_of_pos i (show (0:ℤ) < N by omega)
  omega

theorem extend_frame {M : ℕ → Mat} {N : ℕ} (hN : 0 < N)
    (hp : leftProduct M N = 1) (i : ℤ) :
    leftProduct M (representative N (i+1)) =
      M (representative N i) * leftProduct M (representative N i) := by
  have hn : (0:ℤ) < N := by omega
  have h1 := Int.emod_nonneg i hn.ne'
  have h2 := Int.emod_lt_of_pos i hn
  rw [← show leftProduct M (representative N i + 1) =
    M (representative N i) * leftProduct M (representative N i) from rfl]
  unfold representative
  have hh : (i+1) % (N:ℤ) = (i % (N:ℤ) + 1) % (N:ℤ) := by
    rw [Int.emod_add_emod]
  rw [hh]
  by_cases h : i % (N:ℤ) + 1 = N
  · rw [h, Int.emod_self, show (i % (N:ℤ)).toNat + 1 = N by omega, hp]
    rfl
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  congr 1
  omega

theorem periodic_phase (hη : IsPrimitiveRoot (root r) q) (x : Circle) (n : ℕ) :
    phases r x (n+q) = phases r x n := by
  apply Circle.ext
  simp [phases, pow_add, root] at *
  rw [hη.pow_eq_one]

theorem phase_at (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q) (θ : ℝ) (i : ℤ) :
    phases r (Circle.exp (2*π*θ)) (representative (4*q) i) =
      Circle.exp (2*π*(i*r+θ)) := by
  have hh : (Circle.exp (2*π*r))^q = 1 := by
    apply Circle.ext
    simpa [root] using hη.pow_eq_one
  have hh' : (Circle.exp (2*π*r))^(4*q) = 1 := by rw [Nat.mul_comm, pow_mul, hh, one_pow]
  rw [phases, show 2*π*(i*r+θ) = i*(2*π*r)+2*π*θ by ring,
    Circle.exp_add, Circle.exp_intCast_mul, zpow_eq_zpow_emod' i hh',
    ← zpow_natCast, representative, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]

theorem phase_potential (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q) (θ : ℝ) (i : ℤ) :
    let z : ℂ := phases r (Circle.exp (2*π*θ)) (representative (4*q) i)
    z + z⁻¹ = V r θ i := by
  dsimp only
  rw [phase_at hq hη, V, Circle.coe_exp, Complex.ofReal_mul 2 (Real.cos _), Complex.ofReal_ofNat,
    Complex.ofReal_cos, Complex.cos, neg_mul, Complex.exp_neg]
  ring

/-- At height zero the first column of the 4q-periodic fundamental
frame solves the *unmodified* Harper equation, including n < 0. -/
theorem solution_of_center (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hc : center (root r) q E 1 0 = 0) :
    ∃ (θ : ℝ) (u : ℤ → ℂ) (C : ℝ), u 0 = 1 ∧ (∀ i, ‖u i‖ ≤ C) ∧ Solves r θ E u := by
  let θ : ℝ := ((π/2)/q)/(2*π)
  let x := Circle.exp (2*π*θ)
  have hx : x = centerPhase q := by
    unfold x θ centerPhase
    rw [mul_div_cancel₀ _ (show 2*π ≠ 0 by positivity)]
  let M := factors E 1 0 (phases r x)
  have hp : ∀ n, M (n+q) = M n := by
    intro n
    simp only [M, factors, Function.comp_apply, periodic_phase hη]
  have hd : (leftProduct M q).det = 1 := factors_det (by simp) _ _
  have ht : (leftProduct M q).trace = 0 := by
    unfold M
    rw [hx, factors_trace hq hη, hc]
  have h4 : 0 < 4*q := by omega
  let D (i : ℤ) := leftProduct M (representative (4*q) i)
  let u (i : ℤ) := D i 0 0
  have hD (i : ℤ) : D (i+1) = M (representative (4*q) i) * D i :=
    extend_frame h4 (period_frame hp hd ht) i
  have hm (i : ℤ) : M (representative (4*q) i) = !![(E : ℂ) - V r θ i, 1; -1, 0] := by
    have hh := phase_potential hq hη θ i
    dsimp only at hh
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [M, factors, ConePairing.laurent, c0, p0, q0, z, x]
    linear_combination -hh
  obtain ⟨k,_,hmax⟩ := (Finset.range (4*q)).exists_max_image
    (fun n => ‖leftProduct M n 0 0‖) (Finset.nonempty_range_iff.mpr h4.ne')
  refine ⟨θ,u,‖leftProduct M k 0 0‖,?_,?_,?_⟩
  · simp [u,D,representative,leftProduct]
  · exact fun i => hmax _ (Finset.mem_range.mpr (representative_lt h4 i))
  intro i
  have ha : D i 1 0 = -u (i-1) := by
    have hh := hD (i-1)
    rw [sub_add_cancel, hm] at hh
    rw [hh]
    simp [Matrix.mul_apply,Fin.sum_univ_two,u]
  change D (i+1) 0 0 + u (i-1) + V r θ i * u i = (E : ℂ) * u i
  rw [hD,hm,Matrix.mul_apply,Fin.sum_univ_two,ha]
  simp [u]
  ring

theorem phaseSpectrum_of_center (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hc : center (root r) q E 1 0 = 0) : PhaseSpectrum r E := by
  obtain ⟨θ,u,_,h0,hb,hs⟩ := solution_of_center hq hη hc
  exact ⟨θ,mem_of_bounded hs hb (show u 0 ≠ 0 by simp [h0])⟩

theorem mem_energies_of_centers {α E : ℝ} (hα : Irrational α)
    {r e : ℕ → ℝ} {q : ℕ → ℕ} (hr : Tendsto r atTop (𝓝 α))
    (he : Tendsto e atTop (𝓝 E)) (hq : ∀ n, 0 < q n)
    (hη : ∀ n, IsPrimitiveRoot (root (r n)) (q n))
    (hc : ∀ n, center (root (r n)) (q n) (e n) 1 0 = 0) :
    E ∈ energies α :=
  (energies_iff hα E).mpr (limit_state hr he (fun n =>
    phaseSpectrum_of_center (hq n) (hη n) (hc n)))

end CriticalAMO.Chambers
