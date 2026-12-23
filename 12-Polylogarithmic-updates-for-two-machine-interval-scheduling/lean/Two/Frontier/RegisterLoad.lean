module
public import Two.Frontier.CommandRead

@[expose] public section
namespace Two.Label.Shelf
open Machine Cell

def census (h : Nat) (l : List Job) := balance h (sorted l)

theorem census_ok {h : Nat} {P : Int} {l : List Job} (v : Clean l)
    (p : span h<P) (n : 2*(3*l.length) ≤ capacity h) :
    (census h l).Open P ∧ (census h l).pool.Perm l ∧ (census h l).height=h ∧
      (census h l).reserve=0 := by
  have b : (sorted l).length=3*l.length := (sorted_perm l).length_eq.trans (tickets_len l)
  have k : Small (sorted l) := Small.sort (fun x m => ((mem_tickets ..).mp m).2)
  have w := balanced_good (l:=sorted l) (h:=h) (by omega) k (sorted_order v)
  have g := Open.of_perm w.1 (P:=P) (by rw [balanced_height]; exact p)
    (by rw [balanced_items]; exact sorted_perm l) v
  exact ⟨g.1,g.2,balanced_height ..,by rw [census,w.2,excess,b]; omega⟩

variable {I : Type} {D : Context I} {m h : I → Nat} {l : I → List Job}
  {P : I → Int} {s : I → Shelf} {d : I → Dimensions}

def readTickets (v : Stream 1 D m l (fun _ => rawJob)) :
    Stream 1 D m (fun i => tickets (l i)) (fun _ => Ticket.cell) := by
  apply v.flat (fun _ _ => 3)
  · exact v.size.trans (Budget.enough (Poly.fixed D 3) (fun i => by
      rw [charge_const,Nat.mul_comm]; exact Nat.le_refl _))
  · intro i x _; exact Nat.le_refl _
  · intro J E g k x _ r
    exact ⟨(three_bytes r).weaken (by intro; decide),Budget.le (fun _ => Nat.le_refl _)⟩

def readCensus (v : Stream 1 D m l (fun _ => rawJob)) (b : Short D (fun i => (l i).length))
    (y : Word 1 D (fun i => h i)) (z : Poly D h) :
    Work 2 D m (fun i => (census (h i) (l i)).bytes) := by
  have a : Short D (fun i => (tickets (l i)).length) :=
    ((Short.int D 3).mul b).mono (by simp)
  have t : Stream 2 D m (fun i => sorted (l i)) (fun _ => Ticket.cell) :=
    sortWork (fun i e k => ((mem_tickets ..).mp k).2) a (readTickets v)
  exact build (y.raiseTo 2) z (by simpa only [fun l => (sorted_perm l).length_eq] using
    (show Short D (fun i => (tickets (l i)).length) from a)) t
    (fun i => Small.sort (fun x m => ((mem_tickets ..).mp m).2))

def tapeOf (v : Period 1 D P) (h : ∀ i, Active (P i) (l i))
    (z : Stream 2 D m l (fun _ => Job.bytes)) :
    Work 2 D m (fun i => (fromJobs (P i) (l i)).bytes) := by
  let acc := fun i xs => (fromJobs (P i) xs).bytes
  apply z.foldRight 1 acc (((TapeRead.blank v).read.raiseTo 2).weaken z.read.pos) (fun _ _ => 1)
  · simpa using z.size
  intro J E e k ls rs x g f r
  have a : JobWords 1 E x := JobRead.words f (v.atCtx k)
    (fun j => (h _).2 _ (by rw [g j]; exact List.mem_append_right _ (.head _)))
  let t := fun j => fromJobs (P (e j)) (rs j)
  have w := Fast.set (d:=fun j => (t j).dom.entries (fun x => num ((t j).start x)))
    r (a.tag (v.atCtx k)) (a.l.read.both (Fast.nil E))
  exact (w.raiseTo 2).eq (fun j => Tape.change_bytes (t j) (command (P (e j)) (x j) true))

def initialTape (s : Shelf) (P : Int) := fromJobs P s.labels
def initialGrove (s : Shelf) (d : Dimensions) := Grove.prepare d (s.initialTape d.P)
def openBytes (s : Shelf) (d : Dimensions) := pair s.bytes ((s.initialGrove d).bytes d)

theorem Open.tape {P : Int} {s : Shelf} (h : s.Open P) :
    Represents P (s.initialTape P) s.labels := fromJobs_correct h.pos h.active

theorem Open.size {P : Int} {s : Shelf} (h : s.Open P) :
    (s.initialTape P).size=s.pool.length := by
  rw [h.tape.size,labels,coded,List.length_map]; rfl

def Registry.load (v : Registry D (fun i => (d i).P) s) (p : Scheme D d)
    (b : Budget D m (fun i => (s i).pool.length)) (pos : ∀ i, 1≤m i) :
    Work 3 D m (fun i => (s i).openBytes (d i)) := by
  apply ((v.view.read.weaken pos).raiseTo 3).both
  apply ((tapeOf v.per (fun i => (v.valid i).active) (v.labels b pos)).raiseTo 3).save 1
  intro E k x
  have y : TapeRead 1 E (fun i => (d i).P) (fun i => (s i).initialTape (d i).P) :=
    ⟨v.per.atCtx k,fun i => (v.valid i).tape.valid,x⟩
  apply ((p.atCtx k).load y).adjust
  exact ((b.plusOne pos).atCtx k).smaller (fun i => by rw [(v.valid i).size]; exact Nat.le_refl _)

end Two.Label.Shelf
