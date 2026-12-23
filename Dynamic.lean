import Existence
import Queue

/- Backward induction for the payoff and coverage correspondence. The
   public history can select any independent pair of best replies. Future
   values are passed to the current contest as promised continuation
   outcomes. The interpretation as a public extensive-form game is in Section 4. -/
noncomputable section
open AccessQueue QuoteGame
namespace Dynamic

variable {M f R δ : ℝ}

theorem absent {P Q : Law} {U V : ℝ} (hf : 0 < f) (hm : f < M)
    (hr : M-f < R) (h : Reply P Q M f R U) (g : Reply Q P M f R V) :
    a P = 1 ∧ a Q = 1 ∧ U-(f+R) = 0 ∧ V-(f+R) = 0 := by
  have rp : 0 < R := by linarith
  obtain ⟨m,e,u,v⟩ := all_equilibria h g hf hm rp.le
  rw [rate,if_neg (not_lt.mpr hr.le)] at m u
  rw [e rp,max_self] at m
  exact ⟨(e rp).trans m,m,by rw [u]; ring,by rw [v,u]; ring⟩

-- The two suppliers' losses may differ in the definition. Equality
-- is derived by induction. Only the public slot state is passed on.
inductive Outcome (M f R δ : ℝ) : ℕ → ℝ → ℝ → ℝ → Prop
  | nil : Outcome M f R δ 0 0 0 0
  | next {t : ℕ} {l r w u v : ℝ} {P Q : Law} :
      Outcome M f R δ t l r w →
      Reply P Q M f (δ*l) u → Reply Q P M f (δ*r) v →
      Outcome M f R δ (t+1)
        (R-(u-(f+δ*l))) (R-(v-(f+δ*r))) (1+(1-a P*a Q)*w)

theorem recursion (hf : 0 < f) (hm : f < M) (hr : M-f < R) (hd : 0 < δ)
    {n : ℕ} {l r w : ℝ} (o : Outcome M f R δ n l r w) :
    l = r ∧ (l,w) = path M f R δ n ∧ (0 < l ∨ (l = 0 ∧ w = 0)) := by
  induction o with
  | nil => exact ⟨rfl,rfl,Or.inr ⟨rfl,rfl⟩⟩
  | @next t l r w u v P Q prev h g ih =>
    obtain ⟨lr,pth,sign⟩ := ih
    subst r
    have lp : 0 ≤ l := by rcases sign with s|s; exact s.le; exact s.1.ge 
    obtain ⟨m,e,pay,vu⟩ := all_equilibria h g hf hm (mul_nonneg hd.le lp)
    have bound : rate M f (δ*l) ≤ 1 := by
      rw [← m]; exact max_le (rates P).2 (rates Q).2
    have count : (1-a P*a Q)*w = (1-(rate M f (δ*l))^2)*w := by
      rcases sign with s|s
      · have eq := e (mul_pos hd s)
        rw [← m,eq,max_self,pow_two]
      · rw [s.2,mul_zero,mul_zero]
    refine ⟨by rw [vu],?_,Or.inl ?_⟩
    · rw [path, ← pth, pay, count]
      change (R - -(δ*l)*(1-rate M f (δ*l)), _) =
        (R+δ*l*(1-rate M f (δ*l)), 1+(1-(rate M f (δ*l))^2)*w)
      congr 1
      ring
    · rw [pay]
      nlinarith [mul_nonneg (mul_nonneg hd.le lp) (sub_nonneg.mpr bound)]

theorem exists_outcome (hf : 0 < f) (hm : f < M) (hr : M-f < R) (hd : 0 < δ)
    (n : ℕ) : ∃ l r w, Outcome M f R δ n l r w := by
  induction n with
  | zero => exact ⟨0,0,0,Outcome.nil⟩
  | succ n ih =>
    obtain ⟨l,r,w,o⟩ := ih
    obtain ⟨eq,_,s⟩ := recursion hf hm hr hd o
    subst r
    have lp : 0 ≤ l := by rcases s with h|h; exact h.le; exact h.1.ge
    obtain ⟨P,u,h,_⟩ := symmetric_exists hf hm (mul_nonneg hd.le lp)
    exact ⟨_,_,_,Outcome.next o h h⟩

-- The two applications of the same parameters can use unrelated strategies.
theorem collapse (hf : 0 < f) (hm : f < M) (hr : M-f < R) (hd : 0 < δ)
    {n : ℕ} {l r w l' r' w' : ℝ}
    (old : Outcome M f R δ n l r w)
    (longer : Outcome M f R δ (n+1) l' r' w')
    (cross : M-f ≤ δ*l) : l' = R ∧ w' = 1 := by
  have p := (recursion hf hm hr hd old).2.1
  have q := (recursion hf hm hr hd longer).2.1
  rw [path, ← p, reset M f R δ (l,w) cross] at q
  exact Prod.mk.inj q

#print axioms absent
#print axioms recursion
#print axioms exists_outcome
#print axioms collapse
end Dynamic
