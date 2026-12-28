import FactorTail
namespace Subseries
theorem integer_prefix (A : Set ℕ) (n : ℕ) :
    ∃ a : ℤ, (n.factorial : ℝ) * ∑ i ∈ Finset.range (n+1), term A i = a := by
  classical
  refine ⟨∑ i ∈ Finset.range (n+1), if i ∈ A then (↑(n.factorial / i.factorial) : ℤ) else 0, ?_⟩
  rw [Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hl : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  by_cases hm : i ∈ A
  · rw [ite_eq_left hm, term, Set.indicator_of_mem hm, Int.cast_natCast,
      mul_one_div]
    apply (div_eq_iff (by positivity)).mpr
    rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.factorial_dvd_factorial hl)]
  · rw [ite_eq_right hm, term, Set.indicator_of_notMem hm, mul_zero, Int.cast_zero]

theorem irrational (A : Set ℕ) (ha : A.Infinite) :
    Irrational (∑' i, term A i) := by
  rintro ⟨q,hq⟩
  let n := q.den + 2
  obtain ⟨b,hb⟩ := Nat.dvd_factorial q.den_pos (show q.den ≤ n by unfold n; omega)
  have eq : (n.factorial : ℝ) * ∑' i, term A i = ((q.num * (b : ℤ) : ℤ) : ℝ) := by
    rw [← hq, Rat.cast_def, hb]
    push_cast
    have h : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
    field_simp
  obtain ⟨a,hp⟩ := integer_prefix A n
  rw [← (conv A).sum_add_tsum_nat_add (n+1),mul_add,hp] at eq
  obtain ⟨lo,hi⟩ := tail A ha n (by unfold n; omega)
  have gt : (a : ℝ) < ((q.num * (b : ℤ) : ℤ) : ℝ) := by linarith
  have lt : ((q.num * (b : ℤ) : ℤ) : ℝ) < ((a+1 : ℤ) : ℝ) := by
    rw [Int.cast_add,Int.cast_one]
    linarith
  exact (not_lt_of_ge (Int.lt_add_one_iff.mp (Int.cast_lt.mp lt))) (Int.cast_lt.mp gt)
end Subseries
