module
public import Two.Frontier.Export

@[expose] public section

variable {δ : Nat}
namespace Two.Label

open Machine Cell

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {s t : I → Shelf} {u : I → Mark} {k : I → Letter} {m : I → Nat}

def SealTest {p q : I → Prop} (h : Test δ D p)
    (y : ∀ {J : Type} {E : Context J} {e : J → I}, Access E D e →
      (∀ j, p (e j)) → Test δ E (fun j => q (e j)))
    (n : ∀ {J : Type} {E : Context J} {e : J → I}, Access E D e →
      (∀ j, ¬p (e j)) → Test δ E (fun j => q (e j))) : Test δ D q := by
  letI := h.decisions
  letI : DecidablePred q := fun i =>
    if g : p i then
      (y (Access.pull D (@Subtype.val I p)) Subtype.property).decisions ⟨i,g⟩
    else
      (n (Access.pull D (@Subtype.val I (fun x => ¬p x))) Subtype.property).decisions ⟨i,g⟩
  have a : Fast δ D (fun i => bit (decide (q i))) :=
    h.choose (fun k r => (y k r).bit) (fun k r => (n k r).bit)
  exact a.bitTest.iff (by simp)

def never {p : I → Prop} (D : Context I) (h : ∀ i, ¬p i) : Test δ D p :=
  ⟨fun _ => num 0,(Word.int D 0).read,fun i k => False.elim (h i k),fun _ _ => rfl⟩

def Mark.cell (u : Mark) := pair u.tag.cell (bit u.add)

structure Marker (δ : Nat) (D : Context I) (u : I → Mark) where
  read : Fast δ D (fun i => (u i).cell)
  small : ∀ i, (u i).tag.role<3

def Marker.atCtx (v : Marker δ D u) (r : Access E D e) : Marker δ E (fun j => u (e j)) :=
  ⟨v.read.atCtx r,fun _ => v.small _⟩

def Marker.key (v : Marker δ D u) : Seen δ D (fun i => (u i).tag.key) := by
  have r := v.read
  unfold Mark.cell at r
  exact seenTicket r.left v.small

def Marker.flag (v : Marker δ D u) : Fast δ D (fun i => bit (u i).add) := by
  have r := v.read; unfold Mark.cell at r; exact r.right

def Marker.splice {l : I → List Ticket} (v : Marker δ D u) (h : ∀ i, Small (l i))
    (a : Stream δ D m l (fun _ => Ticket.cell)) :
    Stream δ D m (fun i => (u i).splice (l i)) (fun _ => Ticket.cell) := by
  refine ⟨?_,(a.size.plusOne a.read.pos).smaller (fun i => by
    have := (u i).len (l i)
    have : (u i).add.toNat ≤ 1 := by cases (u i).add <;> decide
    omega)⟩
  apply v.flag.bitTest.choose
  · intro J E e r k
    have b := (v.atCtx r).read
    unfold Mark.cell at b
    exact ((b.left.weaken (a.atCtx r).read.pos).both (a.atCtx r).read).eq
      (fun j => by rw [Mark.splice,ite_eq_left (k j)]; rfl)
  · intro J E e r k
    have b : Stream δ E (fun j => m (e j)) (fun j => (l (e j)).filter (u (e j)).keep)
        (fun _ => Ticket.cell) := by
      apply (a.atCtx r).filter
      intro K F f w x g t
      have p := seenTicket t (fun j => h _ _ (g j))
      have q := v.key.atCtx (r.comp w)
      apply ((p.lt q).or (q.lt p)).iff
      intro j
      rw [Mark.keep,decide_eq_true_eq]
      exact ⟨fun v y => by rw [y] at v; exact irrefl _ (v.elim id id),lt_or_gt⟩
    exact b.read.eq (fun j => by rw [Mark.splice,ite_eq_right (k j)])

def Marker.sorted {l : I → List Ticket} (v : Marker δ D u) (h : ∀ i, Small (l i))
    (b : Short D (fun i => (l i).length)) (a : Stream δ D m l (fun _ => Ticket.cell)) :
    Stream (δ+1) D m (fun i => (u i).sorted (l i)) (fun _ => Ticket.cell) ×'
      Short D (fun i => ((u i).sorted (l i)).length) := by
  have k (i : I) : Small ((u i).splice (l i)) := by
    intro t m
    rcases (u i).sub m with rfl|m
    · exact v.small i
    · exact h i _ m
  have c : Short D (fun i => ((u i).splice (l i)).length) :=
    (b.add (Short.int D 1)).mono (fun i => by
      have := (u i).len (l i)
      have : (u i).add.toNat≤1 := by cases (u i).add <;> decide
      omega)
  exact ⟨sortWork k c (v.splice h a),by simpa [Mark.sorted] using c⟩

namespace Shelf

def Result.cell (p : Result) := pair p.tree.bytes (serial Ticket.cell p.affected)

def View.pack (v : View 0 D s) (w : Marker 0 D u) :
    Work 2 D (fun i => (s i).count+1) (fun i => (Shelf.pack (u i) (s i)).cell) := by
  have a := v.dump (Budget.le (m:=fun i => (s i).count+1) (fun _ => Nat.le_succ _))
    (fun _ => Nat.succ_pos _)
  have w' : Marker 1 D u := ⟨w.read.raiseTo 1,w.small⟩
  obtain ⟨y,k⟩ := w'.sorted (fun i => (v.good i).small) v.len.small a
  exact (build (v.level.raiseTo 2) v.small k y (fun i => (u i).small (v.good i).small (w.small i))).both (a.read.raiseTo 2)

def View.fits (v : View δ D s) (w : Marker δ D u) :
    Test (δ+1) D (fun i => (s i).fits (u i)) := by
  have c := Word.int (δ:=δ) D 2
  have z := ((v.level.natMod (m:=fun _ => 2) c).eqNat (m:=fun _ => 0) (Word.int D 0)).word
    (Word.int D 4) (Word.int D 6)
  have r := (v.level.natDiv (m:=fun _ => 2) c).power
    (v.small.mono (fun _ => Nat.div_le_self ..))
  have a : Word (δ+1) D (fun i => (s i).room) := (z.next.mul r).eq (by
    intro i; simp [room,capacity]; split <;> simp)
  have b : Word δ D (fun i => (u i).add.toNat) :=
    w.flag.digit.eq (fun i => by cases (u i).add <;> rfl)
  exact (v.len.natAdd b).next.leNat a

def select (s : Shelf) (k : Letter) := if routes s.second.items k then s.first else s.second

def glue (s : Shelf) (k : Letter) (t : Shelf) :=
  if routes s.second.items k then fork t s.second else fork s.first t

theorem select_props {s : Shelf} (h : s.Good) (g : ¬s.bottom) (k : Letter) :
    (s.select k).Good ∧ (s.select k).height=s.height-1 ∧ (s.select k).items ⊆ s.items := by
  have a := parts h g
  have v : s.items=s.first.items++s.second.items := by
    conv => lhs; rw [above g,items]
  unfold select
  split
  · exact ⟨a.1,a.2.2.1,fun _ m => by rw [v]; exact List.mem_append_left _ m⟩
  · exact ⟨a.2.1,a.2.2.2.1,fun _ m => by rw [v]; exact List.mem_append_right _ m⟩

def View.select (v : View δ D s) (w : Seen δ D k) (r : ∀ i, ¬(s i).bottom) :
    View δ D (fun i => (s i).select (k i)) := by
  obtain ⟨a,b⟩ := v.fork r
  have u := fun i => select_props (v.good i) (r i) (k i)
  refine ⟨fun i => (u i).1,?_,?_,?_⟩
  · exact (v.level.natSub (m:=fun _ => 1) (Word.int D 1)).eq
      (fun i => by rw [(u i).2.1])
  · exact v.small.mono (fun i => by rw [(u i).2.1]; omega)
  · exact ((b.route w).ite a.read b.read).eq (fun i => by unfold Shelf.select; split <;> rfl)

def View.glue (v : View 0 D s) (w : Seen 0 D k) (r : ∀ i, ¬(s i).bottom) (y : View 0 D t) :
    Fast 1 D (fun i => ((s i).glue (k i) (t i)).bytes) := by
  obtain ⟨a,b⟩ := v.fork r
  exact (((b.route w).raiseTo 1).ite (join y b) (join a y)).eq
    (fun i => by unfold Shelf.glue; split <;> rfl)

end Shelf
end Two.Label
