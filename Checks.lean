import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Selected deterministic checks for "Monochromatic cliques in random
   geometric colourings". No probabilistic theorem is assumed or formalized. -/
namespace GeometricChecks

theorem harmonic_bound (t H x : ℝ) (h : t * (1 + t + H*x) = x^2) :
    t ≤ (1 + H^2/4) * x^2 := by
  linarith only [h, sq_nonneg (t + H*x/2)]

noncomputable def P (u : ℝ) := 9/2 * (1+u)^2 * (1+2*u+4*u^2) - (1+4*u)^3

theorem transition_pos (u : ℝ) (hu : 0 ≤ u) : 0 < P u := by
  rcases eq_or_lt_of_le hu with h | hp
  · subst u
    norm_num [P]
  rcases le_total 1 u with h | h
  · let v := u - 1
    have hv : 0 ≤ v := sub_nonneg.mpr h
    have e : P u = 1 + 6*v + 87/2*v^2 + 53*v^3 + 18*v^4 := by
      unfold v P
      ring
    rw [e]
    positivity
  · let v := (1-u) / u
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr h) hp.le
    have e : P u = u^4 * ((1-v)^2 + 61/2*v^2 + 20*v^3 + 7/2*v^4) := by
      unfold v P
      field_simp
      ring
    rw [e]
    have hq : 0 < (1-v)^2 + 61/2*v^2 := by
      nlinarith [sq_nonneg (v - 1/2)]
    positivity

theorem transition_cost (u : ℝ) (hu : 0 ≤ u) :
    u - Real.log (1+u) ≤ 9/4 * (u*(1+u)/(1+4*u))^2 := by
  let f := fun x : ℝ => 9/4 * (x*(1+x)/(1+4*x))^2 - (x - Real.log (1+x))
  have hd (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt f (x * P x / ((1+x)*(1+4*x)^3)) x := by
    have h₁ : 1+x ≠ 0 := by positivity
    have h₂ : 1+4*x ≠ 0 := by positivity
    have dx := hasDerivAt_id' x
    have da := dx.const_add 1
    have db := (dx.const_mul 4).const_add 1
    have dr := ((dx.mul da).div db h₂)
    have df := ((dr.pow 2).const_mul (9/4)).sub (dx.sub (da.log h₁))
    convert df using 1
    unfold P
    dsimp
    field_simp
    ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have h : 0 ≤ x := interior_subset hx
    rw [(hd x h).deriv]
    have hp := transition_pos x h
    positivity
  have h := hm (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hu) hu
  simpa [f, sub_nonneg] using h

theorem slope_bound (x : ℝ) (h : -1 < x) :
    x * (x^2 / (1+x)) - (Real.log (1+x) - x + x^2/2) ≤ x^2/2 := by
  have hp : 0 < 1+x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hlog
  have e : x * (x^2 / (1+x)) + x - x^2 = 1 - (1+x)⁻¹ := by
    field_simp
    ring
  linarith only [e,hlog]

/-- An incidence array whose column sums are K. Restricting to I keeps
at most b incidences in any column of positive weight. -/
theorem retained_bound {V E : Type} (vertices I : Finset V) (edges : Finset E)
    (D : V → ℝ) (wt : E → ℝ) (inc : V → E → ℝ) (K b : ℝ)
    (hK : 0 < K) (hI : I ⊆ vertices)
    (hw : ∀ e ∈ edges, 0 ≤ wt e)
    (hD : ∀ v ∈ vertices, D v = ∑ e ∈ edges, inc v e * wt e)
    (hfull : ∀ e ∈ edges, ∑ v ∈ vertices, inc v e = K)
    (hcap : ∀ e ∈ edges, 0 < wt e → ∑ v ∈ I, inc v e ≤ b) :
    (I.card : ℝ) ≤ b/K * (∑ v ∈ vertices, D v) + ∑ v ∈ vertices, |1 - D v| := by
  have sums (s : Finset V) (hs : s ⊆ vertices) :
      ∑ v ∈ s, D v = ∑ e ∈ edges, (∑ v ∈ s, inc v e) * wt e := by
    calc
      _ = ∑ v ∈ s, ∑ e ∈ edges, inc v e * wt e :=
        Finset.sum_congr rfl (fun v hv => hD v (hs hv))
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]
  have bound : ∑ v ∈ I, D v ≤ b/K * (∑ v ∈ vertices, D v) := by
    rw [sums I hI, sums vertices (Finset.Subset.refl _), Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    rw [hfull e he, ← mul_assoc, div_mul_cancel₀ b hK.ne']
    rcases (hw e he).eq_or_lt with hz | hp
    · rw [← hz, mul_zero, mul_zero]
    exact mul_le_mul_of_nonneg_right (hcap e he hp) hp.le
  calc
    (I.card : ℝ) = ∑ _v ∈ I, (1 : ℝ) := by simp
    _ ≤ ∑ v ∈ I, (D v + |1-D v|) := by
      refine Finset.sum_le_sum fun v _ => ?_
      linarith only [le_abs_self (1 - D v)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add bound (Finset.sum_le_sum_of_subset_of_nonneg hI
        (fun v _ _ => abs_nonneg _))

#print axioms harmonic_bound
#print axioms transition_pos
#print axioms transition_cost
#print axioms slope_bound
#print axioms retained_bound
end GeometricChecks
