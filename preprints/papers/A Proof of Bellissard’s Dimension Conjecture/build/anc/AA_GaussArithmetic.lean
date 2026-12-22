module

public import AA_GaussConvergent
public import AA_GaussTransfer
public import AA_WronskianWeight

/-! # One arithmetic constant along all rational convergents -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Gauss
open MeasureTheory Wronskian

theorem convergent_arithmetic {a : ℕ → ℕ} {K : ℝ} {n : ℕ}
    (ha : ∀ i, 0 < a i) (hn : 0 < n) (hK : 0 ≤ K)
    (hC : ∀ m : ℕ, (∑ j ∈ Finset.range m, Real.sqrt (a j : ℝ)) ≤ K * m) :
    Arithmetic (convergent a n) (denom a n) K :=
  ⟨hK,a,denom a,n,denom_data ha,hn,rfl,fun _ h => convergent_approx ha h,hC⟩

theorem Typical.arithmetic {α : ℝ} (hα : Typical α) (hs : SqrtDigitBound α)
    {n : ℕ} (hn : 0 < n) :
    Arithmetic (convergent (digitPath α) n) (denom (digitPath α) n) (sqrtCost α) :=
  convergent_arithmetic (fun i => (hα.1 i).2.2.1) hn (zero_le_one.trans (one_le_sqrtCost α))
    hs.cost

theorem ae_arithmetic : ∀ᵐ α ∂frequencies, ∀ n : ℕ, 0 < n →
    Arithmetic (convergent (digitPath α) n) (denom (digitPath α) n) (sqrtCost α) :=
  (ae_typical.and ae_sqrtDigitBound).mono (fun _ h _ hn => h.1.arithmetic h.2 hn)


end CriticalAMO.Gauss
