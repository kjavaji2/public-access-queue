import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Algebraic and recursive certificates. Dynamic.lean connects these definitions
   to the independent mixed strategies in Equilibrium.lean. -/
noncomputable section
namespace AccessQueue

theorem endpoints {M f d a b l : ℝ} (hd : 0 < d) (h : a ≤ b)
    (h0 : 0 ≤ b) (hb : b < 1) (hf : 0 < f)
    (high : l = M*b) (mix : l = f+d*a) (active : f+d*b ≤ l) :
    a = b ∧ d < M-f ∧ b = f/(M-d) := by
  have eq : a = b := by
    apply le_antisymm h
    by_contra! h'
    nlinarith [mul_lt_mul_of_pos_left h' hd]
  have id : (M-d)*b = f := by rw [eq] at mix; nlinarith
  have md : 0 < M-d := pos_of_mul_pos_left (by rw [id]; exact hf : 0 < (M-d)*b) h0
  refine ⟨eq, ?_, (eq_div_iff md.ne').2 (by nlinarith)⟩
  nlinarith [mul_lt_mul_of_pos_left hb md]

def silence (M f d : ℝ) : ℝ := if d < M-f then f/(M-d) else 1

def step (M f R δ : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  let d := δ*s.1
  let a := silence M f d
  (R + d*(1-a), 1+(1-a^2)*s.2)

def path (M f R δ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | n+1 => step M f R δ (path M f R δ n)

theorem reset (M f R δ : ℝ) (s : ℝ × ℝ) (h : M-f ≤ δ*s.1) :
    step M f R δ s = (R,1) := by
  simp [step, silence, if_neg (not_lt.mpr h)]

theorem periodic (M f R δ : ℝ) (k t : ℕ)
    (h : M-f ≤ δ*(path M f R δ k).1) :
    path M f R δ (k+1+t) = path M f R δ (1+t) := by
  induction t with
  | zero =>
    rw [Nat.add_zero, Nat.add_zero, path, reset M f R δ _ h]
    simp [path, step]
  | succ t ih =>
    exact congrArg (step M f R δ) ih

theorem criterion (M f x δ : ℝ) (hf : 0 < f) (hx : x < M-f) :
    M-f ≤ x+δ*x*(1-f/(M-x)) ↔ M ≤ (1+δ)*x := by
  have hm : 0 < M-x := by linarith
  have hb : 0 < M-f-x := by linarith
  have eq : (M-x)*(x+δ*x*(1-f/(M-x))-(M-f)) =
      (M-f-x)*((1+δ)*x-M) := by
    field_simp
    ring
  rw [← sub_nonneg, ← sub_nonneg (b := M) (a := (1+δ)*x)]
  exact ⟨fun h => nonneg_of_mul_nonneg_right (eq ▸ mul_nonneg hm.le h) hb,
    fun h => nonneg_of_mul_nonneg_right (eq.symm ▸ mul_nonneg hb.le h) hm⟩

-- Identity behind the global optimum on the active interval.
def gain (M f d : ℝ) := d*(1-f^2/(M-d)^2)

theorem stationary_gap (M f p x : ℝ)
    (hp : p < M) (hx : x < M) (root : (M-p)^3 = f^2*(M+p)) :
    (M+p)*(M-x)^2*(gain M f p - gain M f x) =
    (p-x)^2 * (2*M^2 - x*(M+p)) := by
  have hp' : M-p ≠ 0 := (sub_pos.mpr hp).ne'
  have hx' : M-x ≠ 0 := (sub_pos.mpr hx).ne'
  have hp2 : (M+p)*gain M f p = 2*p^2 := by
    unfold gain
    calc
      _ = (M+p)*p - p*(f^2*(M+p))/(M-p)^2 := by ring
      _ = _ := by rw [← root]; field_simp; ring
  calc
    _ = (M-x)^2*((M+p)*gain M f p) -
        ((M+p)*x*(M-x)^2 - x*(f^2*(M+p))) := by
      unfold gain
      field_simp
      ring
    _ = _ := by rw [hp2, ← root]; ring

-- Recover the discount factor from two consecutive interior states.
theorem recover (x y a δ : ℝ) (hx : 0 < x) (ha : a < 1)
    (h : y = x + δ*x*(1-a)) :
    (y-x)/(x*(1-a)) = δ := by
  have hp : 0 < x*(1-a) := mul_pos hx (sub_pos.mpr ha)
  apply (div_eq_iff hp.ne').2
  rw [h]
  ring

-- The simplest downstream example. q is demand intercept less marginal cost.
theorem downstream (q : ℝ) :
    (q/3)^2 - (q/4)^2 = 7*q^2/144 ∧ (q/4)^2 - 7*q^2/144 = q^2/72 := by
  constructor <;> ring

#print axioms recover
#print axioms downstream
#print axioms endpoints
#print axioms periodic
#print axioms criterion
#print axioms stationary_gap
end AccessQueue
