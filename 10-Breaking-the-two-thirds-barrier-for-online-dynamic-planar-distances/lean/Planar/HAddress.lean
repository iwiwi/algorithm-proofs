module
public import Planar.HCollect

@[expose] public section

namespace Planar.SCPU.Heap
open Cell Credit QCircuit
variable {K P n i j : Nat} {s : Store} {p : Names} {x : Cell}

theorem Valid.fits (b : Valid K s p) (h : load s p ≤ K) : Fits K s := by
  have u (i) : (s.slot i).l ≤ K ∧ (s.slot i).r ≤ K := by
    by_cases w : s.slot i = blank
    · rw [w];exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    exact b.child w
  refine ⟨b.root_bound,u,?_,b.look,?_,b.max_refs,?_,by have := b.capacity;omega,
    fun i t => (b.available _ t).2.1,by unfold load at h;omega,b.tasks⟩
  · intro i m
    apply Classical.byContradiction;intro y
    obtain ⟨x,k,rfl⟩ := b.alive _ y
    exact Nat.not_le_of_lt m (b.bound _ k)
  · intro a m
    obtain ⟨y,k,rfl⟩ := b.found _ m
    rw [←b.slot _ k];exact u _
  · intro i m
    have z : s.root ≠ i := Nat.ne_of_lt (Nat.lt_of_le_of_lt b.root_bound m)
    rw [b.counted,hit_ne z,Nat.add_zero]
    apply total_zero
    intro x v
    have w := u (p.id x)
    rw [b.slot _ v] at w
    rw [Frame.out,hit_ne (Nat.ne_of_lt (Nat.lt_of_le_of_lt w.1 m)),
      hit_ne (Nat.ne_of_lt (Nat.lt_of_le_of_lt w.2 m))]

theorem Room.fits (h : Room K s p n) : Fits K s :=
  h.1.fits (Nat.le_trans (Nat.le_add_right ..) h.2)

theorem Live.fits (h : Live K P s x) (w : 2*P ≤ K) : Fits K s := by
  obtain ⟨_,b,_,a⟩ := h
  exact b.fits (Nat.le_trans a w)

/-- Two counter changes implement each operation, including equal children. -/
def bump (m : Nat → Nat) (i : Nat) :=
  if i = 0 then m else patch m i (m i + 1)
def drop (m : Nat → Nat) (i : Nat) :=
  if i = 0 then m else patch m i (m i - 1)

theorem bump_eq (m : Nat → Nat) (i j) : bump m i j = m j + hit i j := by
  by_cases z : i = 0
  · simp [bump,hit,z];omega
  by_cases k : j = i
  · rw [k,hit_self z,bump,ite_eq_right z,patch,ite_eq_left rfl]
  rw [hit_ne (Ne.symm k),bump,ite_eq_right z,patch,ite_eq_right k,Nat.add_zero]

theorem drop_eq (m : Nat → Nat) (i j) : drop m i j = m j - hit i j := by
  by_cases z : i = 0
  · simp [drop,hit,z];split <;> omega
  by_cases k : j = i
  · rw [k,hit_self z,drop,ite_eq_right z,patch,ite_eq_left rfl]
  rw [hit_ne (Ne.symm k),drop,ite_eq_right z,patch,ite_eq_right k,Nat.sub_zero]

theorem Store.install_local (s : Store) (d ds a) :
    (s.install d ds a).refs = bump (bump s.refs a.l) a.r :=
  funext fun i => by rw [bump_eq,bump_eq];simp only [install,Frame.out,Nat.add_assoc]

theorem Store.release_local (s : Store) (d ds) :
    (s.release d ds).refs = drop (drop s.refs (s.slot d).l) (s.slot d).r :=
  funext fun i => by rw [drop_eq,drop_eq];simp only [release,Frame.out,Nat.sub_sub]

theorem Store.assign_local (s : Store) (d) :
    (s.assign d).refs = bump (drop s.refs s.root) d :=
  funext fun i => by rw [bump_eq,drop_eq];rfl

theorem Valid.sweep_prefix (b : Valid K s p) (v : Ptr p s.root x) (m : load s p ≤ K)
    (n : Nat) : Fits K (s.sweep n) := by
  induction n generalizing s p with
  | zero => exact b.fits m
  | succ n ih =>
    by_cases l : s.todo = []
    · rw [Store.no_work l];exact b.fits m
    obtain ⟨q,h,w,e⟩ := b.pop l v
    exact ih h w (by omega)

theorem Valid.commit_prefix (b : Valid K s p) (v : Ptr p i x) (m : load s p + 1 ≤ K)
    (n : Nat) : Fits K ((s.assign i).sweep n) := by
  apply (b.setRoot v.holds).sweep_prefix (x:=x) v
  simp only [load,Store.assign,List.length_cons] at m ⊢;omega

end Planar.SCPU.Heap
