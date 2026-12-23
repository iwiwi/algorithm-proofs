module

public import Diameter.StackProbe

@[expose] public section

namespace Diameter.Polygon

inductive Move where
  | finish
  | fromGreen (c : Nat) (tile : Tree) (rest : Stack)
  | fromRed (d : Nat) (tile : Tree) (rest : Stack)
  deriving Repr

def advance (q : Test) (a b : Nat) : Stack → Stack → Meter Move
  | [], [] => ⟨.finish,1⟩
  | (c,t)::xs, [] => ⟨.fromGreen c t xs,1⟩
  | [], (d,u)::ys => ⟨.fromRed d u ys,1⟩
  | (c,t)::xs, (d,u)::ys =>
    let z := q a c d b
    ⟨if z.out then .fromRed d u ys else .fromGreen c t xs,z.work+1⟩

def Moves (p g h : Edges) (m a b : Nat) (x y : Stack) : Move → Prop
  | .finish => a+1 = b
  | .fromGreen c t xs => Fits p a c t ∧ p c b ∧ Green p g m c xs ∧ weight xs < weight x
  | .fromRed d t ys => Fits p d b t ∧ p a d ∧ Red p h m d ys ∧ weight ys < weight y

variable {p g h : Edges} {l m r fee a b c d : Nat} {q : Test} {x y : Stack}
  {t u : Tree}

theorem green_move (M : Merge p g h l m r q fee) (lo : l ≤ a)
    (k : Green p g m a ((c,t)::x)) (keep : p a c) (next : p c b) :
    Moves p g h m a b ((c,t)::x) y (.fromGreen c t x) := by
  cases k with
  | cons f _ rest =>
    have := rest.le
    have := f.lt
    have := f.size
    exact ⟨f.inheritTree M.green M.full (fun i j e => M.left (by omega) (by omega) e) keep,
      next,rest,by simp only [weight]; omega⟩

theorem red_move (M : Merge p g h l m r q fee) (hi : b ≤ r)
    (k : Red p h m b ((d,t)::y)) (keep : p d b) (next : p a d) :
    Moves p g h m a b x ((d,t)::y) (.fromRed d t y) := by
  cases k with
  | cons f _ rest =>
    have := rest.gt
    have := f.lt
    have := f.size
    exact ⟨f.inheritTree M.red M.full (fun i j e => M.right (by omega) (by omega) e) keep,
      next,rest,by simp only [weight]; omega⟩

theorem Green.range (k : Green p g m a ((c,t)::x)) : a < c ∧ c ≤ m := by
  cases k with | cons f _ s => exact ⟨f.lt,s.le⟩

theorem Red.range (k : Red p h m b ((d,t)::y)) : m < d ∧ d < b := by
  cases k with | cons f _ s => exact ⟨s.gt,f.lt⟩

theorem advance_spec (M : Merge p g h l m r q fee) (lo : l ≤ a) (hi : b ≤ r)
    (k : Green p g m a x) (j : Red p h m b y) (ab : p a b)
    (G : ReadyGreen p m a b x) (H : ReadyRed p m a b y) :
    (advance q a b x y).work ≤ fee + 1 ∧
    Moves p g h m a b x y (advance q a b x y).out := by
  have := k.le
  have := j.gt
  by_cases small : b ≤ a + 1
  · have ex : x = [] := by
      cases x with
      | nil => rfl
      | cons head tail =>
        cases head
        have := k.range
        omega
    have ey : y = [] := by
      cases y with
      | nil => rfl
      | cons head tail =>
        cases head
        have := j.range
        omega
    rw [ex,ey]
    exact ⟨by simp [advance],by simp only [advance,Moves]; omega⟩
  obtain ⟨i,ai,ib,first,second⟩ := M.full.split ab (by omega)
  by_cases im : i ≤ m
  · obtain ⟨t,s,rfl⟩ := G i ai im first second
    have result := green_move (y:=y) M lo k first second
    cases y with
    | nil => exact ⟨by simp [advance],result⟩
    | cons head ys =>
      obtain ⟨d,u⟩ := head
      obtain ⟨md,db⟩ := j.range
      have cost := M.cost lo ai (by omega) db hi
      have answer := M.no lo ai (by omega) db hi second
      simp only [advance,answer,Bool.false_eq_true,ite_false]
      exact ⟨by omega,result⟩
  obtain ⟨t,s,rfl⟩ := H i (by omega) ib first second
  have result := red_move (x:=x) M hi j second first
  cases x with
  | nil => exact ⟨by simp [advance],result⟩
  | cons head xs =>
    obtain ⟨c,u⟩ := head
    obtain ⟨ac,cm⟩ := k.range
    have cost := M.cost lo ac (by omega) ib hi
    have answer := M.yes lo ac (by omega) ib hi first
    simp only [advance,answer,ite_true]
    exact ⟨by omega,result⟩

end Diameter.Polygon
