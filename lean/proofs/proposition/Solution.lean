import Target
import IrrationalSum

theorem wishpool_solution : wishpool_target_prop := by
  intro A ha
  unfold factorialSubsum419523
  rw [tsum_subtype A (fun i : ℕ => 1 / (i.factorial : ℝ))]
  exact Subseries.irrational A ha
