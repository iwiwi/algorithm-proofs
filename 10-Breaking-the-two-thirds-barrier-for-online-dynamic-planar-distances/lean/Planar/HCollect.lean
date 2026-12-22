module
public import Planar.HRelease

@[expose] public section

namespace Planar.SCPU.Heap
open Cell Credit QCircuit
variable {K P n i : Nat} {s t : Store} {p q : Names} {x y : Cell} {ds : List Nat}

theorem Valid.skip (b : Valid K s p) (m : s.todo = i::ds)
    (h : ¬(s.slot i ≠ blank ∧ s.refs i = 0)) : Valid K {s with todo := ds} p := by
  refine ⟨b.toShape,b.main,b.free,b.available,b.capacity,b.slot,b.alive,b.table,b.found,
    b.counted,?_,fun j w => b.tasks j (m.symm ▸ List.mem_cons_of_mem i w)⟩
  intro j l u
  have a := b.queued _ l u
  rw [m,List.mem_cons] at a
  exact a.resolve_left (by rintro rfl;exact h ⟨l,u⟩)

theorem Valid.pop (b : Valid K s p) (m : s.todo ≠ []) (v : Ptr p s.root x) :
    ∃ q, Valid K s.pop q ∧ Ptr q s.pop.root x ∧ load s.pop q + 1 = load s p := by
  cases d : s.todo with
  | nil => contradiction
  | cons i ds =>
    rw [Store.pop,d]
    dsimp only
    split
    · rename_i h
      obtain ⟨z,w,rfl⟩ := b.alive _ h.1
      have u : Dead K s p z ds := ⟨b,w,d,h.2⟩
      exact ⟨_,u.released,⟨u.known v.1 (fun a => u.noRoot (a ▸ v.2)),v.2⟩,u.decrease⟩
    · rename_i h
      exact ⟨p,b.skip d h,v,by simp only [load,d,List.length_cons];omega⟩

theorem Store.no_work (m : s.todo = []) (n : Nat) : s.sweep n = s := by
  have a : s.pop = s := by rw [pop,m]
  induction n with
  | zero => rfl
  | succ n ih => rw [sweep,a,ih]

theorem Valid.collect (b : Valid K s p) (v : Ptr p s.root x) (m : arena [] x P) (n : Nat) :
    ∃ q, Valid K (s.sweep n) q ∧ Ptr q (s.sweep n).root x ∧
      (load (s.sweep n) q ≤ 2*P ∨ load (s.sweep n) q + n ≤ load s p) := by
  induction n generalizing s p with
  | zero => exact ⟨_,b,v,.inr (Nat.le_refl _)⟩
  | succ n ih =>
    by_cases l : s.todo = []
    · rw [Store.no_work l]
      exact ⟨_,b,v,.inl (b.empty v.1 v.2 l m)⟩
    obtain ⟨y,h,c,w⟩ := b.pop l v
    obtain ⟨q,g,e,o⟩ := ih h c
    rw [Store.sweep]
    exact ⟨q,g,e,o.imp_right (by intro;omega)⟩

/-- The allocator retains a single application root between requests. -/
def Live (K P : Nat) (s : Store) (x : Cell) :=
  ∃ p, Valid K s p ∧ Ptr p s.root x ∧ load s p ≤ 2*P

theorem Live.init (K P : Nat) : Live K P (Store.start K) nil :=
  ⟨baseNames,start K,⟨.inl rfl,rfl⟩,Nat.zero_le _⟩

theorem Growth.commit (b : Growth K s p t q n) (w : Heap.load s p ≤ 2*P)
    (j : Ptr q i y) (m : arena [] y P) :
    Live K P (t.commit i n) y := by
  obtain ⟨v,h,r,g⟩ := (b.ok.setRoot j.holds).collect (x:=y) j m (n+1)
  refine ⟨v,h,r,g.elim id ?_⟩
  have e : Heap.load (t.assign i) q = Heap.load t q + 1 := by
    simp only [Heap.load,Store.assign,List.length_cons];omega
  unfold Store.commit;have := b.load;omega

theorem Builds.commit (r : Store × Nat) (b : Builds K s p n r y) (w : load s p ≤ 2*P)
    (m : arena [] y P) : Live K P (r.1.commit r.2 n) y := by
  obtain ⟨q,h,j⟩ := b
  exact h.commit w j m

end Planar.SCPU.Heap
