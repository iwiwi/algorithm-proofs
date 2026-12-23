module
public import Two.Frontier.GroveRun

@[expose] public section
namespace Two

def Dimensions.Editable (s : Dimensions) (l : List Edit) := ∀ e ∈ l, e.Within s.P

theorem Dimensions.room.sub {s : Dimensions} {n m : Nat} (h : s.room n) (g : m≤n) :
    s.room m := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Machine.bits_mono (show (m:Int).natAbs≤(n:Int).natAbs from g))) _) h

theorem Dimensions.Editable.sub {s : Dimensions} {l r : List Edit} (h : s.Editable l)
    (b : r ⊆ l) : s.Editable r := fun _ m => h _ (b m)

namespace Grove
def sweep (s : Dimensions) (g : Grove) (l : List Edit) := l.foldl (fun a e => a.edit s e) g
def total (s : Dimensions) (g : Grove) (l : List Edit) := (g.sweep s l).cost s-g.cost s+1

variable {s : Dimensions} {g : Grove} {l : List Edit}

theorem sweep_snoc (s : Dimensions) (g : Grove) (l : List Edit) (e : Edit) :
    g.sweep s (l++[e])=(g.sweep s l).edit s e := by simp [sweep,List.foldl_append]

theorem sweepAge (s : Dimensions) (g : Grove) (l : List Edit) :
    (g.sweep s l).age=g.age+l.length := by
  induction l generalizing g with
  | nil => rfl
  | cons e l ih =>
    change ((g.edit s e).sweep s l).age=_
    rw [ih,nextAge,List.length_cons]; omega

theorem Good.sweep (v : g.Good s) (u : s.Editable l) (h : s.room (g.age+l.length)) :
    (g.sweep s l).Good s ∧ (g.sweep s l).base=g.base ∧
    g.cost s+l.length ≤ (g.sweep s l).cost s := by
  induction l generalizing g with
  | nil => exact ⟨v,rfl,Nat.le_refl _⟩
  | cons e l ih =>
    have i := u e (.head _)
    have d := h.sub (m:=g.age+1) (by rw [List.length_cons]; omega)
    have q := v.next i d
    have k := (v.ready i d).base
    have p := v.pay i d
    have b : g.cost s+1 ≤ (g.edit s e).cost s := by unfold due at p; omega
    have y := ih q.1 (u.sub (List.subset_cons_of_subset _ (List.Subset.refl _)))
      (h.sub (by rw [nextAge,List.length_cons]; omega))
    exact ⟨y.1,y.2.1.trans q.2,Nat.le_trans (by rw [List.length_cons]; omega) y.2.2⟩

theorem Good.total (v : g.Good s) (u : s.Editable l) (h : s.room (g.age+l.length)) :
    l.length+1≤g.total s l := by
  have := (v.sweep u h).2.2
  unfold Grove.total
  omega

end Grove
end Two
