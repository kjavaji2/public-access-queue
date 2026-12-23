import Dynamic
noncomputable section
open AccessQueue QuoteGame
namespace Design

def late (M f D W z : ℝ) := 1+z*(1-(rate M f (z*D))^2)*W
def early (M f D W z : ℝ) := (1-z)*late M f D W 0 + z*late M f D W 1
variable {M f D W z p : ℝ}

-- Direct identification from equilibrium play even if the suffix is
-- never reached. No selection at d=0 enters a positive suffix weight.
theorem actual {P Q : Law} {U V : ℝ} (hf : 0 < f) (hm : f < M)
    (hD : 0 < D) (hz : 0 ≤ z) (h : Reply P Q M f (z*D) U)
    (g : Reply Q P M f (z*D) V) :
    1+z*(1-a P*a Q)*W = late M f D W z := by
  rcases hz.eq_or_lt with h0|hp
  · simp [late,← h0]
  obtain ⟨m,e,_,_⟩ := all_equilibria h g hf hm (mul_pos hp hD).le
  unfold late
  rw [← m,e (mul_pos hp hD),max_self,pow_two]

theorem full (hD : M-f ≤ D) : late M f D W 1 = 1 := by
  simp [late,rate,not_lt.mpr hD]

theorem disclosure (hD : M-f ≤ D) : early M f D W z = 1 := by
  unfold early
  rw [full hD]
  simp [late]

theorem improvement (hf : 0 < f) (hW : 0 < W) (hD : M-f ≤ D)
    (hz : 0 < z) (cut : z*D < M-f) :
    early M f D W z < late M f D W z ∧ late M f D W 1 < late M f D W z := by
  have md : 0 < M-z*D := by linarith
  have u : f/(M-z*D) < 1 := (div_lt_one md).mpr (by linarith)
  have v := div_pos hf md
  have t : 0 < 1-(f/(M-z*D))^2 := sub_pos.mpr (by rw [pow_two]; exact (mul_lt_of_lt_one_right v u).trans u)
  have x : 1 < late M f D W z := by
    unfold late
    rw [rate,if_pos cut]
    exact lt_add_of_pos_right _ (mul_pos (mul_pos hz t) hW)
  rw [disclosure hD,full hD]
  exact ⟨x,x⟩

theorem interior_gain (hx : z*D < M-f) :
    D*(late M f D W z-1) = W*gain M f (z*D) := by
  unfold late gain
  rw [rate, if_pos hx,div_pow]
  ring

-- Given the positive cubic root in the active region, the interior
-- optimum strictly dominates every different feasible probability in
-- the collapse region. The root's existence is shown in the paper.
theorem strict_optimum (hf : 0 < f) (hW : 0 < W) (hD : M-f ≤ D)
    (hp : 0 < p) (pb : p < M-f) (root : (M-p)^3 = f^2*(M+p))
    (_hz : 0 ≤ z) (ne : z ≠ p/D) : late M f D W z < late M f D W (p/D) := by
  have dp : 0 < D := by linarith
  have mp : 0 < M := by linarith
  have pe : p/D*D = p := (eq_div_iff dp.ne').mp rfl
  have pc : p/D*D < M-f := by rwa [pe]
  by_cases b : z*D < M-f
  · have xx : z*D ≠ p := fun h => ne ((eq_div_iff dp.ne').2 h)
    have a1 : 0 < 2*M^2-z*D*(M+p) := by
      linarith only [mul_lt_mul_of_pos_right (show z*D < M from by linarith)
        (show 0 < M+p from by linarith),mul_lt_mul_of_pos_left (show p < M from by linarith) mp]
    have a2 := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm xx))) a1
    rw [← stationary_gap M f p (z*D) (by linarith) (by linarith) root] at a2
    have gp := pos_of_mul_pos_right a2
      (mul_nonneg (by linarith : 0 ≤ M+p) (sq_nonneg _))
    have pos := mul_lt_mul_of_pos_left (sub_pos.mp gp) hW
    have h1 := interior_gain (W := W) pc
    have h2 := interior_gain (W := W) b
    rw [pe] at h1
    rw [← h2, ← h1] at pos
    exact (sub_lt_sub_iff_right (1:ℝ)).mp (lt_of_mul_lt_mul_left pos dp.le)
  · have y := (improvement hf hW hD (div_pos hp dp) pc).2
    rw [full hD] at y
    have yz : late M f D W z = 1 := by simp [late,rate,b]
    rwa [yz]

#print axioms actual
#print axioms improvement
#print axioms strict_optimum
end Design
