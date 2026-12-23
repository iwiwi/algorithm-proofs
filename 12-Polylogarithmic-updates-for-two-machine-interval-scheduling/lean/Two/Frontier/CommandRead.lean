module
public import Two.Frontier.RegisterRead

@[expose] public section
namespace Two.Label.Shelf
open Machine Cell

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {s : I → Shelf} {P : I → Int} {j : I → Job} {u : I → Request} {m : I → Nat}
  {l : I → List Job} {b : I → Bool}

def rawCons (w : Stream 2 D m l (fun _ => rawJob))
    (f : Fast 2 D (fun i => rawJob (j i))) : Stream 2 D m (fun i => j i::l i) (fun _ => rawJob) :=
  ⟨(f.weaken w.read.pos).both w.read,w.size.plusOne w.read.pos⟩

def rawMaybe (w : Stream 2 D m l (fun _ => rawJob))
    (f : Fast 2 D (fun i => rawJob (j i))) (g : Test 2 D (fun i => b i)) :
    Stream 2 D m (fun i => if b i then j i::l i else l i) (fun _ => rawJob) :=
  ⟨(g.ite (rawCons w f).read w.read).eq (fun _ => by split <;> rfl),
    (w.size.plusOne w.read.pos).smaller (fun i => by split <;> simp)⟩

def Registry.actions (v : Registry D P s) (w : Stream 2 D m l (fun _ => rawJob))
    (g : ∀ i, l i ⊆ (s i).pool) (b : Bool) :
    Stream 2 D m (fun i => actions (P i) b ((l i).map (s i).encode)) (commands I) := by
  simp only [Shelf.actions,List.map_map]
  apply w.map
  intro J E e r x h read
  have u := (v.atCtx r).encode (fun j => g _ (h j)) read
  exact (u.tag ((v.per.atCtx r).next)).read.both ((Fast.bitConst _ b).both u.l.read)

def Registry.renew (v : Registry D P s) (h : ∀ i, RawLegal (s i).pool (u i))
    (w : Fast 2 D (fun i => rawEdit (u i))) (b : Budget D m (fun i => (s i).pool.length))
    (p : ∀ i, 1≤m i) :
    Stream 2 D m (fun i => (u i).apply (s i).pool) (fun _ => rawJob) := by
  have q := v.request h w
  have z := v.jobs b p
  have f := z.filter (fun i x => decide (x.id ≠ ((u i).job (s i).pool).id)) (by
    intro J E e r x t f
    exact (symEQ (x:=fun j => (x j).id) (y:=fun j => ((u (e j)).job (s (e j)).pool).id)
      f.left (q.2.atCtx r).left).neg.iff (by simp))
  refine ⟨(q.1.bitTest.ite (rawCons z q.2).read f.read).eq ?_,
    (b.plusOne p).smaller (fun i => ((h i).len (v.valid i).clean).1)⟩
  intro i
  have r := h i
  cases g : u i with
  | insert => rfl
  | erase k =>
    rw [g] at r
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp r
    simp only [Request.add,Bool.false_eq_true,ite_false,Request.job,
      (known (v.valid _).clean.1 m).1,Request.apply]

def Registry.next (v : Registry D P s) (h : ∀ i, Update (P i) (s i) (u i))
    (a : Fast 1 D (fun i => ((s i).after (u i)).bytes)) :
    Registry D P (fun i => (s i).after (u i)) := by
  refine ⟨v.per,fun i => (h i).correct.1,fun i => (h i).correct.1.good,?_,?_,a⟩
  · exact v.view.level.eq (fun i => by rw [(h i).level])
  · exact v.view.small.mono (fun i => Nat.le_of_eq (h i).level)

def Registry.script (v : Registry D P s) (h : ∀ i, Update (P i) (s i) (u i))
    (w : Fast 2 D (fun i => rawEdit (u i))) (r : Fast 1 D (fun i => ((s i).run (u i)).cell))
    (price : Budget D m (fun i => (s i).fee (u i))) :
    Stream 2 D m (fun i => (s i).script (P i) (u i)) (commands I) := by
  have q := v.request (fun i => (h i).valid) w
  unfold Result.cell at r
  have a : Stream 2 D (fun i => (s i).fee (u i)) (fun i => ((s i).run (u i)).affected)
      (fun _ => Ticket.cell) :=
    ⟨(r.right.raiseTo 2).weaken (fun i => (h i).cost),Budget.le (fun i => Nat.le_trans (Nat.le_succ _) (h i).touched)⟩
  have y : Stream 2 D m (fun i => (s i).changed (u i)) (fun _ => rawJob) := by
    have z := (a.adjust price).map (fun _ => Ticket.job) (fun _ => rawJob)
      (by intro J E e k x t f; exact f.right)
    apply z.filter
    intro J E e k x t f
    exact (symEQ (x:=fun j => (x j).id) (y:=fun j => ((u (e j)).job (s (e j)).pool).id)
      f.left (q.2.atCtx k).left).neg.iff (by simp)
  have c : Stream 2 D m (fun i => (s i).removals (u i)) (fun _ => rawJob) := by
    have eq : (fun i => (s i).removals (u i)) =
        (fun i => if (!(u i).add) then (u i).job (s i).pool :: (s i).changed (u i)
          else (s i).changed (u i)) := by
      funext i; unfold removals; cases (u i).add <;> rfl
    rw [eq]
    exact rawMaybe y q.2 q.1.bitNot.bitTest
  have d : Stream 2 D m (fun i => (s i).additions (u i)) (fun _ => rawJob) :=
    rawMaybe y q.2 q.1.bitTest
  exact (v.actions c (fun i => (h i).old) false).cat
    ((v.next h r.left).actions d (fun i => (h i).new) true)

end Two.Label.Shelf
