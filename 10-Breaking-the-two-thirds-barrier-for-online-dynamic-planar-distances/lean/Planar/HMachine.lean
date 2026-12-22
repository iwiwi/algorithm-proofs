module
public import Planar.HCode

@[expose] public section

namespace Planar.SCPU.Heap
variable {K : Nat} {p : Cmd} {z : Save} {l : List Save} {s : State}

theorem Save.pack (d : z.fits K) (a : z.known p) : ∃ u : Line K p, u.unpack = z := by
  obtain ⟨j,_⟩ := List.mem_iff_get.mp (book_mem p)
  cases z with
  | next q =>
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp a
    exact ⟨⟨0,i,j,0,0⟩,congrArg Save.next eq⟩
  | also q k =>
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp a
    exact ⟨⟨1,i,j,⟨k,Nat.lt_succ_of_le d⟩,0⟩,congrArg (fun q => Save.also q k) eq⟩
  | pair k => exact ⟨⟨2,j,j,⟨k,Nat.lt_succ_of_le d⟩,0⟩,rfl⟩
  | check q t k =>
    obtain ⟨u,x⟩ := List.mem_iff_get.mp a.1
    obtain ⟨v,y⟩ := List.mem_iff_get.mp a.2
    exact ⟨⟨3,u,v,⟨k,Nat.lt_succ_of_le d⟩,0⟩,by rw [←x,←y];rfl⟩
  | enter q t =>
    obtain ⟨u,x⟩ := List.mem_iff_get.mp (child_walk a).1
    obtain ⟨v,y⟩ := List.mem_iff_get.mp (child_walk a).2
    exact ⟨⟨4,u,v,0,0⟩,by rw [←x,←y];rfl⟩
  | one q k =>
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp a
    exact ⟨⟨5,i,j,⟨k,Nat.lt_succ_of_le d⟩,0⟩,congrArg (fun q => Save.one q k) eq⟩
  | two q t k b =>
    obtain ⟨u,x⟩ := List.mem_iff_get.mp (child_walk a).1
    obtain ⟨v,y⟩ := List.mem_iff_get.mp (child_walk a).2
    exact ⟨⟨6,u,v,⟨k,Nat.lt_succ_of_le d.1⟩,⟨b,Nat.lt_succ_of_le d.2⟩⟩,by rw [←x,←y];rfl⟩
  | merge q k b =>
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp a
    exact ⟨⟨7,i,j,⟨k,Nat.lt_succ_of_le d.1⟩,⟨b,Nat.lt_succ_of_le d.2⟩⟩,
      congrArg (fun q => Save.merge q k b) eq⟩

theorem Saved.buffer (h : Saved K l) (u : l.length ≤ K) (a : StackCode p l) :
    ∃ v : Buffer K (Line K p), v.contents Line.unpack = l := by
  obtain ⟨j,_⟩ := List.mem_iff_get.mp (book_mem p)
  exact Heap.buffer Line.unpack ⟨0,j,j,0,0⟩ l u (fun f m => Save.pack (h f m) (a f m))

theorem Inside.image (h : Inside K s) (v : CodeAt p s) :
    ∃ z : Image K p, z.unpack = s := by
  cases s with
  | run t i q a =>
    obtain ⟨b,x,u,w⟩ := h
    obtain ⟨k,g⟩ := b.bank
    obtain ⟨c,l⟩ := List.mem_iff_get.mp v.1
    obtain ⟨y,d⟩ := u.buffer w v.2
    exact ⟨⟨k,⟨i,Nat.lt_succ_of_le x⟩,some c,y⟩,by simp [Image.unpack,d,g];exact l⟩
  | ret t i a =>
    obtain ⟨b,x,u,w⟩ := h
    obtain ⟨k,g⟩ := b.bank
    obtain ⟨y,d⟩ := u.buffer w v
    exact ⟨⟨k,⟨i,Nat.lt_succ_of_le x⟩,none,y⟩,by simp [Image.unpack,d,g]⟩

end Planar.SCPU.Heap
