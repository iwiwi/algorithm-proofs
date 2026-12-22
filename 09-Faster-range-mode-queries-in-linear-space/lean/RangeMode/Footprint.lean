module

public import RangeMode.Mixing

@[expose] public section

namespace RangeMode.Mix
open Probe

theorem total_plus (q r : Nat) (f : Nat → Nat) :
    total (q+r) f = total q f + total r (fun i => f (q+i)) := by
  induction r with
  | zero => simp [total]
  | succ r ih =>
    rw [Nat.add_succ,total,ih,total,Nat.add_assoc]

theorem four_product (x y : Nat) : 4 * (x*y) ≤ (x+y)^2 := by
  have aux (a b : Nat) (h : a ≤ b) : 4 * (a*b) ≤ (a+b)^2 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have e : 4 * (a * (a+d)) + d^2 = (a+(a+d))^2 := by grind
    exact Nat.le_of_add_right_le (Nat.le_of_eq e)
  by_cases h : x ≤ y
  · exact aux x y h
  · rw [Nat.mul_comm x,Nat.add_comm x]; exact aux y x (by omega)

namespace Component

theorem no_both {a b : Nat} (he : a ≠ b) (D : Data) (T : Component) :
    ¬ (T.owns a b D = true ∧ T.owns b a D = true) := by
  induction T with
  | stop => simp [owns]
  | get i f ih =>
    by_cases h : i = a
    · simp [owns,h,he]
    by_cases g : i = b
    · simp [owns,g,Ne.symm he]
    rw [owns,owns,ite_eq_right h,ite_eq_right h,ite_eq_right g,ite_eq_right g]
    exact ih _

theorem cost_one {a b : Nat} (he : a ≠ b) (D : Data) (T : Component) :
    bit (T.links a b D) + bit (T.links b a D) ≤
    bit (decide (a ∈ T.path D)) * bit (decide (b ∈ T.path D)) := by
  cases h : T.links a b D with
  | false =>
    cases g : T.links b a D with
    | false => exact Nat.zero_le _
    | true =>
      have hv := Bool.and_eq_true _ _ |>.mp g
      simp [owns_in hv.1,of_decide_eq_true hv.2,bit]
  | true =>
    have hv := Bool.and_eq_true _ _ |>.mp h
    have hh : T.owns b a D = false := by
      cases h' : T.owns b a D
      · rfl
      · exact False.elim (no_both he D T ⟨hv.1,h'⟩)
    simp [links,hh,owns_in hv.1,of_decide_eq_true hv.2,bit]

def work (D : Data) (T : Component) :=
  if (T.path D).length < 2 then 0 else (T.path D).length ^ 2

theorem quadratic (q : Nat) (D : Data) (T : Component) :
    4 * interactions [T] q D ≤ T.work D := by
  let f := fun i => bit (decide (i ∈ T.path D))
  let u := total q f
  let v := total q (fun j => f (q+j))
  have hs : u+v ≤ (T.path D).length := by
    unfold u v; rw [← total_plus]; exact total_mem _ _
  have hh : interactions [T] q D ≤ u*v := by
    have he : u*v = total q (fun i => total q (fun j => f i * f (q+j))) := by
      simp only [u,v,total_scale,Nat.mul_comm (f _) (total _ _)]
      rw [Nat.mul_comm]
    rw [he]
    unfold interactions
    apply total_le; intro i hi
    apply total_le; intro j _
    simp only [link,List.any_cons,List.any_nil,Bool.or_false]
    exact cost_one (by omega) D T
  have he := Nat.le_trans (Nat.mul_le_mul_left 4 hh)
    (Nat.le_trans (four_product u v) (Nat.pow_le_pow_left hs 2))
  unfold work
  split
  · have h1 : (T.path D).length ^ 2 ≤ 1^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  · exact he

end Component

def work (ps : Parts) (D : Data) := (ps.map (Component.work D)).sum

theorem link_cons (T : Component) (ps : Parts) (a b : Nat) (D : Data) :
    bit (link (T :: ps) a b D) ≤ bit (link [T] a b D) + bit (link ps a b D) := by
  change bit (T.links a b D || link ps a b D) ≤
    bit (T.links a b D || false) + bit (link ps a b D)
  cases T.links a b D <;> cases link ps a b D <;> decide

theorem work_bound (ps : Parts) (q : Nat) (D : Data) :
    4 * interactions ps q D ≤ work ps D := by
  induction ps with
  | nil => simp [interactions,link,bit,total_const,work]
  | cons T ps ih =>
    have he : interactions (T::ps) q D ≤ interactions [T] q D + interactions ps q D := by
      unfold interactions
      rw [← total_add]
      apply total_le; intro i _
      rw [← total_add]
      apply total_le; intro j _
      have h1 := link_cons T ps i (q+j) D
      have h2 := link_cons T ps (q+j) i D
      omega
    have hu := Nat.mul_le_mul_left 4 he
    rw [Nat.mul_add] at hu
    exact Nat.le_trans hu (Nat.add_le_add (T.quadratic q D) ih)

theorem bounded_depth {ps : Parts} {S k : Nat} {D : Data} (hs : ps.length ≤ S)
    (hd : ∀ T ∈ ps, (T.path D).length ≤ k) : work ps D ≤ S*k^2 := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right (k^2) hs)
  induction ps with
  | nil => simp [work]
  | cons T ps ih =>
    have he : T.work D ≤ k^2 := by
      unfold Component.work; split
      · exact Nat.zero_le _
      · exact Nat.pow_le_pow_left (hd T List.mem_cons_self) 2
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Nat.add_le_add he
    apply ih
    · simp at hs; omega
    · exact fun t h => hd t (List.mem_cons_of_mem _ h)

end RangeMode.Mix
