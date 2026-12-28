import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Subseries
noncomputable def term (A : Set ℕ) : ℕ → ℝ :=
  A.indicator (fun i => 1 / (i.factorial : ℝ))

theorem conv (A : Set ℕ) : Summable (term A) := by
  have h : Summable (fun i : ℕ => 1 / (i.factorial : ℝ)) := by
    simpa using Real.summable_pow_div_factorial 1
  exact h.indicator A

theorem decay (n : ℕ) (hn : 2 ≤ n) (i : ℕ) :
    (n.factorial : ℝ) / ((i+(n+1)).factorial : ℝ) ≤ (1/2:ℝ)^i * (1/3) := by
  have base : (2 : ℝ) ≤ n := by exact_mod_cast hn
  induction i with
  | zero =>
    rw [zero_add, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_zero]
    have hp : (0:ℝ) < n.factorial := by positivity
    field_simp
    nlinarith
  | succ i ih =>
    rw [Nat.succ_add, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    have p : (2:ℝ) ≤ ↑(i+(n+1)) + (1:ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [mul_comm (↑(i+(n+1)) + (1:ℝ)), ← div_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left p (by positivity : (0:ℝ) ≤ (1/2:ℝ)^i)]

theorem tail (A : Set ℕ) (ha : A.Infinite) (n : ℕ) (hn : 2 ≤ n) :
    let x := (n.factorial : ℝ) * ∑' i : ℕ, term A (i+(n+1))
    0 < x ∧ x < 1 := by
  have h := (summable_nat_add_iff (n+1)).mpr (conv A)
  have hp : (0:ℝ) < n.factorial := by positivity
  dsimp only
  constructor
  · obtain ⟨m,hm,hgt⟩ := ha.exists_gt n
    refine mul_pos hp (h.tsum_pos ?_ (m-(n+1)) ?_)
    · intro i
      by_cases he : i+(n+1) ∈ A
      · rw [term,Set.indicator_of_mem he]; positivity
      · rw [term,Set.indicator_of_notMem he]
    · rw [Nat.sub_add_cancel hgt,term,Set.indicator_of_mem hm]
      positivity
  · rw [← tsum_mul_left]
    have g := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    refine lt_of_le_of_lt ((h.mul_left _).tsum_le_tsum ?_ (g.mul_right (1/3))) ?_
    · intro i
      by_cases he : i+(n+1) ∈ A
      · rw [term,Set.indicator_of_mem he,mul_one_div]
        exact decay n hn i
      · rw [term,Set.indicator_of_notMem he,mul_zero]
        positivity
    · rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
end Subseries
