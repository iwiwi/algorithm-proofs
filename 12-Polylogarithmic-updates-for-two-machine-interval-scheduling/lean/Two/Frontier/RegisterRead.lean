module
public import Two.Frontier.RepeatEdits

@[expose] public section
namespace Two.Label.Shelf
open Machine Cell

structure Registry {I : Type} (D : Context I) (P : I → Int) (s : I → Shelf) where
  per : Period 1 D P
  valid : ∀ i, (s i).Open (P i)
  view : View 1 D s

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {s : I → Shelf} {P : I → Int} {j : I → Job} {u : I → Request} {m : I → Nat}

def Registry.atCtx (v : Registry D P s) (r : Access E D e) :
    Registry E (fun j => P (e j)) (fun j => s (e j)) :=
  ⟨v.per.atCtx r,fun _ => v.valid _,v.view.atCtx r⟩

def Registry.ask (v : Registry D P s) (h : ∀ i, j i ∈ (s i).pool) (r : Nat) (k : r<3)
    (w : Seen 2 D (fun i => (Ticket.mk (j i) r).key)) :
    Word 2 D (fun i => place (s i).ledger (Ticket.mk (j i) r).key) ×
    Fast 2 D (fun i => rawJob (j i)) := by
  have z := fun i => (v.valid i).group.hit (h i) r k
  let x := fun i => Row.mk (place (s i).ledger (Ticket.mk (j i) r).key) ⟨j i,r⟩
  have a (i : I) : x i ∈ (s i).ledger ∧ (x i).tag=⟨j i,r⟩ := by
    obtain ⟨b,c,t⟩ := z i
    have e : x i = b := by
      unfold x
      rw [← t,← Row.key, (v.valid i).aligned.atRow c]
    exact ⟨e.symm ▸ c,rfl⟩
  have y : (fun i => (x i).key) = (fun i => (Ticket.mk (j i) r).key) := by
    funext i; rw [Row.key,(a i).2]
  rw [←y] at w
  have p := v.view.find w (fun i => (a i).1)
  unfold row Ticket.cell at p
  have b : Word 2 D (fun i => (x i).pos) :=
    ⟨p.left,v.per.short (fun i => Int.le_of_lt ((v.valid i).aligned.bounds _ (a i).1).1)
      (fun i => ((v.valid i).aligned.bounds _ (a i).1).2)⟩
  exact ⟨b.eq (fun i => by
    rw [← (v.valid i).aligned.atRow (a i).1,Row.key,(a i).2]),
    p.right.right.eq (fun i => by rw [(a i).2])⟩

def Registry.encode (v : Registry D P s) (h : ∀ i, j i ∈ (s i).pool)
    (w : Fast 2 D (fun i => rawJob (j i))) :
    JobWords 2 D (fun i => (s i).encode (j i)) :=
  ⟨(v.ask h 0 (by decide) (seenHandle (x:=fun i => (j i).id) w.left)).1.toNat,
    (v.ask h 2 (by decide) (seenStart w)).1.toNat,
    (v.ask h 1 (by decide) (seenFinish w)).1.toNat⟩

def payload : Request → Cell
  | .insert j => rawJob j
  | .erase i => sym i

theorem payload_eq (u : Request) : rawEdit u=pair (bit u.add) (payload u) := by cases u <;> rfl

def Registry.request (v : Registry D P s) (h : ∀ i, RawLegal (s i).pool (u i))
    (w : Fast 2 D (fun i => rawEdit (u i))) :
    Fast 2 D (fun i => bit (u i).add) ×
    Fast 2 D (fun i => rawJob ((u i).job (s i).pool)) := by
  have a := w.eq (fun _ => payload_eq _)
  refine ⟨a.left,?_⟩
  apply (Fast.bitTest a.left).choose
  · intro J E e r k
    exact (a.right.atCtx r).eq (fun j => by
      have y := k j; cases g : u (e j) <;> rw [g] at y <;> first | contradiction | rfl)
  · intro J E e r k
    let z := fun j => (u (e j)).job (s (e j)).pool
    have f (j : J) : z j ∈ (s (e j)).pool ∧ payload (u (e j))=sym (z j).id := by
      have y := k j
      have p := h (e j)
      unfold z
      cases g : u (e j) with
      | insert t => rw [g] at y; contradiction
      | erase i =>
        rw [g] at p
        obtain ⟨t,q,rfl⟩ := List.mem_map.mp p
        rw [payload,Request.job,(known (v.valid _).clean.1 q).1]
        exact ⟨q,rfl⟩
    have b := seenHandle (x:=fun j => (z j).id) ((a.right.atCtx r).eq (fun j => (f j).2))
    exact ((v.atCtx r).ask (fun j => (f j).1) 0 (by decide) b).2

def three_bytes {δ : Nat} (h : Fast δ D (fun i => rawJob (j i))) :
    Fast δ D (fun i => serial Ticket.cell (three (j i))) := by
  have mk (t : Nat) : Fast δ D (fun i => (Ticket.mk (j i) t).cell) :=
    (Word.int D t).read.both h
  exact (mk 0).both ((mk 1).both ((mk 2).both (Fast.nil _)))

def Registry.update (v : Registry D P s) (h : ∀ i, Update (P i) (s i) (u i))
    (w : Fast 2 D (fun i => rawEdit (u i))) :
    Work 2 D (fun i => (s i).fee (u i)) (fun i => ((s i).run (u i)).cell) := by
  have q := v.request (fun i => (h i).valid) w
  exact v.view.play (fun i => (h i).recipe) q.1 (three_bytes q.2) (n:=3) (fun _ => rfl)

def Registry.jobs (v : Registry D P s)
    (b : Budget D m (fun i => (s i).pool.length)) (p : ∀ i, 1≤m i) :
    Stream 2 D m (fun i => (s i).pool) (fun _ => rawJob) := by
  have a := v.view.dump (m:=m) (b.trans (Budget.enough (Poly.fixed D 3) (by
    intro i; rw [(v.valid _).len]; exact Nat.le_refl _))) p
  have t := a.filter (fun _ x => decide (x.role=0)) (by
    intro J E e k x g f
    exact ((seenTicket f (fun i => (v.valid _).good.small _ (g i))).role.eqNat
      (m:=fun _ => 0) (Word.int _ 0)).iff (by simp [Ticket.key]))
  simp only [pool_def,owners]
  exact t.map (fun _ => Ticket.job) (fun _ => rawJob) (by
    intro J E f k x u z; exact z.right)

def Registry.labels (v : Registry D P s)
    (b : Budget D m (fun i => (s i).pool.length)) (p : ∀ i, 1≤m i) :
    Stream 2 D m (fun i => (s i).labels) (fun _ => Job.bytes) :=
  (v.jobs b p).map (fun i => (s i).encode) (fun _ => Job.bytes)
    (fun r _ h w => ((v.atCtx r).encode h w).bytes)

end Two.Label.Shelf
