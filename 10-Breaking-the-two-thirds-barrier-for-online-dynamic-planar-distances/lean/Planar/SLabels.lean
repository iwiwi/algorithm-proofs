module
public import Planar.SDirectory

@[expose] public section

namespace Planar.SCPU
open Cell QFast QSettle
variable {V E : Type} [DecidableEq V] {b : Book V} {W k H a : Nat} {e : V → Nat}
    {v : V} {L : List (V × Nat)} {x : Hub}

def marks (e : V → Nat) : List (V × Nat) → Cell
  | [] => nil
  | (v,a)::xs => Trie.set (marks e xs) (e v) (nat a)

theorem writeback_other (L : List (V × Nat)) (r : Labels V)
    (u : v ∉ L.map Prod.fst) : writeback L r v = r v := by
  induction L generalizing r with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨w,a⟩ := p
    simp only [List.map_cons,List.mem_cons] at u
    rw [writeback,ih _ (fun q => u (.inr q)),Book.alter,ite_eq_right (fun e => u (.inl e))]

theorem writeback_here (q : (L.map Prod.fst).Nodup) (r : Labels V)
    (m : (v,a) ∈ L) : writeback L r v = some a := by
  induction L generalizing r with
  | nil => contradiction
  | cons p xs ih =>
    obtain ⟨w,c⟩ := p
    obtain ⟨ne,z⟩ := List.nodup_cons.mp q
    rw [writeback]
    rcases List.mem_cons.mp m with h|h
    · cases h
      rw [writeback_other _ _ ne,Book.alter,ite_eq_left rfl]
    · exact ih z _ h

theorem read_marks (inj : ∀ x y, e x = e y → x = y) (q : (L.map Prod.fst).Nodup) (v : V) :
    Trie.get (marks e L) (e v) = token (writeback L (fun _ => none) v) := by
  suffices ∀ r : Labels V, Trie.get (marks e L) (e v) =
      (if v ∈ L.map Prod.fst then token (writeback L r v) else nil) by
    rw [this (fun _ => none)]
    split
    · rfl
    · rename_i ne;rw [writeback_other _ _ ne];rfl
  induction L with
  | nil => simp [marks]
  | cons p xs ih =>
    obtain ⟨w,c⟩ := p
    obtain ⟨ne,z⟩ := List.nodup_cons.mp q
    intro r
    rw [marks,Trie.read_write,writeback]
    by_cases s : v = w
    · subst v
      rw [writeback_other _ _ ne]
      simp [Book.alter,token]
    · rw [ite_eq_right (fun y => s (inj _ _ y)),ih z (Book.alter r w (some c))]
      simp only [List.map_cons,List.mem_cons,s,false_or]

namespace Trace

def path (b : Book V) (k : Nat) (x : Hub) := (extract b b.index k x).settled
def moves (b : Book V) (k : Nat) (x : Hub) :=
  Credit.total (fun v => (b.index v).length) ((path b k x).map Prod.fst)

theorem step (q : b.top x = some (v,a)) (k : Nat) :
    path b (k+1) x = (v,a)::path b k (b.batch a (b.index v) x) := by
  simp only [path,extract,q]

theorem stop (q : b.top x = none) (k : Nat) : path b k x = [] := by
  cases k <;> simp [path,extract,q]

structure Safe (b : Book V) (k W : Nat) (x : Hub) : Prop where
  bank : Bank.Good b x W
  unique : ((path b k x).map Prod.fst).Nodup
  bound : ∀ v a, (v,a) ∈ path b k x → a ≤ W
  fresh : ∀ v ∈ (path b k x).map Prod.fst, ∀ j ∈ b.index v, Book.seen x j = none

theorem Safe.notice (r : Safe b k W x) : moves b k x ≤ b.volume :=
  Book.notify_once _ r.unique

theorem Safe.jobs (r : Safe b (k+1) W x) (q : b.top x = some (v,a)) :
    a ≤ W ∧ Bank.Jobs b W (b.index v) x := by
  have m : (v,a) ∈ path b (k+1) x := by rw [step q];exact List.mem_cons_self
  have z := r.fresh v (List.mem_map.mpr ⟨_,m,rfl⟩)
  exact ⟨r.bound v a m,r.bank,fun j h => ⟨((Book.mem_index j v).mp h).1,z _ h⟩,
    b.indexed_once _⟩

theorem Safe.next (r : Safe b (k+1) W x) (t : b.valid H) (q : b.top x = some (v,a)) :
    Safe b k W (b.batch a (b.index v) x) := by
  obtain ⟨small,jobs⟩ := r.jobs q
  obtain ⟨_,u,z,f⟩ := r
  rw [step q] at u z f
  obtain ⟨ne,unique⟩ := List.nodup_cons.mp u
  refine ⟨jobs.finish t small,unique,fun v a m => z v a (List.mem_cons_of_mem _ m),?_⟩
  intro w m j y
  have h : j ∉ b.index v := by
    intro l
    have eq := ((Book.mem_index j v).mp l).2.symm.trans ((Book.mem_index j w).mp y).2
    exact ne (eq.symm ▸ m)
  rw [Book.seen_batch,ite_eq_right h]
  exact f _ (List.mem_cons_of_mem _ m) j y

theorem boot {P : Problem V E} {δ : V → Nat}
    (t : b.valid H) (ok : Complete P δ (b.solve k).result)
    (u : ((b.solve k).settled.map Prod.fst).Nodup)
    (small : ∀ v, P.active v → δ v ≤ W) :
    Safe b k W b.initial := by
  refine ⟨Bank.Good.start t W,u,?_,fun _ _ _ _ => b.initial_seen _⟩
  intro v a h
  obtain ⟨m,d⟩ := ok.sound _ _ (writeback_here u (fun _ => none) h)
  rw [←d];exact small _ m

end Trace
end Planar.SCPU
