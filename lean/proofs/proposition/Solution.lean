import Target
import Mathlib.Tactic

open scoped BigOperators
open MotzkinAnnihilation

private theorem localPower_entry (r : Fin 5) (x y : Fin 3) :
    localPower r x y = if height x = height y + exponent r then 1 else 0 := by
  have lowerSquare : lowering ^ 2 = !![0, 0, 0; 0, 0, 0; 1, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_three, lowering]
  have raiseSquare : raising ^ 2 = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_three, raising]
  fin_cases r <;> fin_cases x <;> fin_cases y <;>
    simp only [localPower, lowerSquare, raiseSquare] <;>
    simp [raising, lowering, exponent, height]

private theorem sigma_entry (N : ℕ) (e : ℤ) (a b : MotzkinWord N) :
    sigma N e a b = if totalHeight a = totalHeight b + e then 1 else 0 := by
  classical
  have bounds : ∀ x y : Fin 3,
      0 ≤ height x - height y + 2 ∧ height x - height y + 2 < 5 := by decide
  let r₀ : Fin N → Fin 5 := fun i =>
    ⟨(height (a i) - height (b i) + 2).toNat, by
      have := bounds (a i) (b i)
      omega⟩
  have hr₀ (i : Fin N) : exponent (r₀ i) = height (a i) - height (b i) := by
    have := bounds (a i) (b i)
    simp only [exponent, r₀]
    omega
  have sum_r₀ : ∑ i, exponent (r₀ i) = totalHeight a - totalHeight b := by
    simp only [hr₀, totalHeight, Finset.sum_sub_distrib]
  have other_zero (r : Fin N → Fin 5) (hr : r ≠ r₀) :
      ∏ i, localPower (r i) (a i) (b i) = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hr
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [localPower_entry, ite_eq_right]
    intro he
    apply hi
    apply Fin.ext
    have := hr₀ i
    simp only [exponent] at he this
    omega
  have product_r₀ : ∏ i, localPower (r₀ i) (a i) (b i) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    rw [localPower_entry, ite_eq_left]
    rw [hr₀]
    omega
  unfold sigma
  by_cases h : totalHeight a = totalHeight b + e
  · rw [ite_eq_left h, Finset.sum_eq_single r₀ (fun r _ hr => other_zero r hr)]
    · exact product_r₀
    · intro hnot
      exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)).elim
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro r hr
    apply other_zero
    intro he
    subst r
    have := (Finset.mem_filter.mp hr).2
    omega

private theorem height_inverse_translate {N : ℕ} (b : MotzkinWord N) :
    totalHeight ((rotateWord N).symm b) = totalHeight b := by
  unfold totalHeight
  change (∑ i : Fin N, height (b (finRotate N i))) = ∑ i : Fin N, height (b i)
  exact Equiv.sum_comp (finRotate N) (fun i => height (b i))

private theorem sigma_translate {N : ℕ} (e : ℤ) (ψ : MotzkinWord N → ℂ) :
    (sigma N e).mulVec (translate ψ) = (sigma N e).mulVec ψ := by
  funext a
  simp only [Matrix.mulVec, dotProduct, translate]
  calc
    (∑ b, sigma N e a b * ψ ((rotateWord N).symm b)) =
        ∑ b, sigma N e a ((rotateWord N).symm b) * ψ ((rotateWord N).symm b) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [sigma_entry, sigma_entry, height_inverse_translate]
    _ = ∑ b, sigma N e a b * ψ b :=
      Equiv.sum_comp (rotateWord N).symm (fun b => sigma N e a b * ψ b)

theorem wishpool_solution : wishpool_target_prop := by
  intro N _ ψ E c _ _ htranslate hc
  have annihilate (e : ℤ) : (sigma N e).mulVec ψ = 0 := by
    have he := sigma_translate e ψ
    rw [htranslate, Matrix.mulVec_smul] at he
    funext a
    have ha := congrFun he a
    change c * (sigma N e).mulVec ψ a = (sigma N e).mulVec ψ a at ha
    change (sigma N e).mulVec ψ a = 0
    have hz : (c - 1) * (sigma N e).mulVec ψ a = 0 := by
      rw [sub_mul, one_mul, ha, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc)
  exact ⟨annihilate 1, annihilate (-1)⟩
