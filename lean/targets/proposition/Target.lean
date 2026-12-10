import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Real.Irrational

def wishpool_target_prop : Prop :=
  let a : ℕ → ℕ := fun n => (round ((n : ℝ) / Real.sqrt 2)).toNat
  let s : ℕ → ℝ := fun m =>
    (riemannZeta (3 : ℂ)).re -
      Finset.sum (Finset.range m) (fun k => 1 / ((k : ℝ) + 1) ^ 3)
  ∀ n : ℕ, 1 ≤ n →
    let threshold : ℝ := 1 / (n : ℝ) ^ 2
    s (a n) < threshold ∧ threshold < s (a n - 1)
