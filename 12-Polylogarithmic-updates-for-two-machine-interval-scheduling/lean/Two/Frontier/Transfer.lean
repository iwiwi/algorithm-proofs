module
public import Two.Frontier.Register

@[expose] public section
namespace Two.Label.Shelf

variable {s : Shelf} {P : Int} {u : Request} {j : Job}

namespace Update
variable (v : Update P s u)
include v

theorem common :
    s.changed u ⊆ u.common s.pool := by
  intro j m
  obtain ⟨k,n⟩ := List.mem_filter.mp m
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp k
  rcases List.mem_append.mp (v.recipe.play.subset h) with p|p
  · have e := ((mem_three ..).mp p).1
    exact False.elim (of_decide_eq_true n (congrArg Job.id e))
  · exact ((mem_tickets ..).mp p).1

theorem before (j : Job) :
    j ∈ s.pool ↔ j ∈ s.removals u ∨ (j∈u.common s.pool ∧ j∉s.changed u) := by
  have a := (Request.split v.book.clean v.valid).1
  rw [a.mem_iff,removals]
  have k : j ∈ s.changed u → j ∈ u.common s.pool := fun m => v.common m
  split <;> grind

theorem later (j : Job) :
    j ∈ (s.after u).pool ↔ j ∈ s.additions u ∨ (j∈u.common s.pool ∧ j∉s.changed u) := by
  have a := (Request.split v.book.clean v.valid).2.1
  rw [v.correct.2.mem_iff,a.mem_iff,additions]
  have k : j ∈ s.changed u → j ∈ u.common s.pool := fun m => v.common m
  split <;> grind

theorem old : s.removals u ⊆ s.pool := fun _ m => (v.before _).mpr (.inl m)
theorem new : s.additions u ⊆ (s.after u).pool := fun _ m => (v.later _).mpr (.inl m)

theorem untouched (m : j∈u.common s.pool) (n : j∉s.changed u) :
    j ∉ s.removals u ∧ s.encode j=(s.after u).encode j := by
  have d : j.id ≠ (u.job s.pool).id :=
    fun e => (Request.split v.book.clean v.valid).2.2 (List.mem_map.mpr ⟨j,m,e⟩)
  have h (r : Nat) (k : r<3) :
      place s.ledger (Ticket.key ⟨j,r⟩) = place (s.after u).ledger (Ticket.key ⟨j,r⟩) := by
    obtain ⟨x,y,f⟩ := v.book.group.hit ((v.before _).mpr (.inr ⟨m,n⟩)) r k
    have a : x.tag ∉ (s.run u).affected := by
      intro g
      apply n
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x.tag,g,by rw [f]⟩,decide_eq_true d⟩
    have b := v.recipe.play.stable 0 x y a
    rw [←f]
    exact (v.book.aligned.atRow y).trans (v.correct.1.aligned.atRow b).symm
  constructor
  · rw [removals]; split
    · exact n
    · exact fun p => (List.mem_cons.mp p).elim (fun g => d (congrArg Job.id g)) n
  · have a : place s.ledger (handle j.id)=place (s.after u).ledger (handle j.id) := h 0 (by decide)
    have b : place s.ledger (start j)=place (s.after u).ledger (start j) := h 2 (by decide)
    have c : place s.ledger (finish j)=place (s.after u).ledger (finish j) := h 1 (by decide)
    rw [encode,encode,named,named,a,b,c]

theorem lengths : (s.removals u).length ≤ s.fee u ∧ (s.additions u).length ≤ s.fee u := by
  have h : (s.changed u).length+1 ≤ s.fee u := by
    apply Nat.le_trans _ v.touched
    have a : (s.changed u).length ≤ ((s.run u).affected.map Ticket.job).length := List.length_filter_le ..
    rw [List.length_map] at a; omega
  unfold removals additions
  split <;> simp only [List.length_cons] <;> omega

end Update

def outgoing (s : Shelf) (u : Request) := (s.removals u).map s.encode
def incoming (s : Shelf) (u : Request) := (s.additions u).map (s.after u).encode
def actions (P : Int) (b : Bool) (l : List Job) := l.map (fun j => command P j b)
def script (P : Int) (s : Shelf) (u : Request) :=
  actions P false (s.outgoing u) ++ actions P true (s.incoming u)

namespace Update
variable (v : Update P s u)
include v

theorem gone : s.outgoing u ⊆ s.labels := by
  intro a m
  obtain ⟨j,k,rfl⟩ := List.mem_map.mp m
  exact v.book.hit (v.old k)

theorem added : s.incoming u ⊆ (s.after u).labels := by
  intro a m
  obtain ⟨j,k,rfl⟩ := List.mem_map.mp m
  exact v.correct.1.hit (v.new k)

theorem covers (x : Job) :
    x ∈ (s.after u).labels ↔ x ∈ s.incoming u ∨ (x ∈ s.labels ∧ x ∉ s.outgoing u) := by
  constructor
  · intro m
    obtain ⟨j,k,rfl⟩ := List.mem_map.mp m
    rcases (v.later j).mp k with z|⟨a,b⟩
    · exact .inl (List.mem_map_of_mem z)
    have h := v.untouched a b
    have p := (v.before j).mpr (.inr ⟨a,b⟩)
    change (s.after u).encode j ∈ _ ∨ ((s.after u).encode j ∈ _ ∧ (s.after u).encode j ∉ _)
    rw [←h.2]
    refine .inr ⟨v.book.hit p,?_⟩
    intro y
    obtain ⟨i,r,e⟩ := List.mem_map.mp y
    have w := v.book.aligned.id_ne v.book.group (v.old r) p (congrArg Job.id e)
    exact h.1 (v.book.clean.unique (v.old r) p w ▸ r)
  · rintro (h|⟨h,k⟩)
    · exact v.added h
    obtain ⟨j,a,rfl⟩ := List.mem_map.mp h
    rcases (v.before j).mp a with m|⟨m,n⟩
    · exact False.elim (k (List.mem_map_of_mem m))
    change s.encode j ∈ _
    rw [(v.untouched m n).2]
    exact v.correct.1.hit ((v.later j).mpr (.inr ⟨m,n⟩))

theorem within {d : Dimensions} (h : d.P=P) : d.Editable (s.script P u) := by
  subst P
  intro e r
  rcases List.mem_append.mp r with r|r
  · obtain ⟨j,m,rfl⟩ := List.mem_map.mp r
    exact command_ok (v.book.active.2 _ (v.gone m)) _
  · obtain ⟨j,m,rfl⟩ := List.mem_map.mp r
    exact command_ok (v.correct.1.active.2 _ (v.added m)) _

theorem count : (s.script P u).length ≤ 2*s.fee u := by
  simp only [script,actions,incoming,outgoing,List.length_append,List.length_map]
  have := v.lengths
  omega

end Update
end Two.Label.Shelf
