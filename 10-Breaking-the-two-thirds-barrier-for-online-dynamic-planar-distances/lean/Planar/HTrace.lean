module
public import Planar.HControl

@[expose] public section

namespace Planar.SCPU.Heap
open State

variable {K i j n : Nat} {s t : Store} {p : Cmd}
    {a b c d : State} {l : List Save} {m : Nat}

theorem Path.push (w : Path K b c m) (pre : Inside K a) (u : a.tick K = some (b,n)) :
    Path K a c (n+m) := (Path.tick pre w.pre u).join w
theorem Path.pop (w : Path K a b m) (post : Inside K c) (u : b.tick K = some (c,n)) :
    Path K a c (m+n) := w.join (Path.tick w.post post u)

theorem Path.connect (v : Path K a b m) (w : Path K c d n) (u : b.tick K = some (c,1)) :
    Path K a d (m+1+n) := (v.pop w.pre u).join w

set_option maxHeartbeats 3200000 in
theorem Exec.path (e : Exec K p s i t j n) (h : Saved K l) (r : l.length + n ≤ K) :
    ∃ m, n ≤ m ∧ m ≤ 3*n ∧ Path K (.run s i p l) (.ret t j l) m := by
  induction e generalizing l with
  | @op f s i a b c =>
    have q := a.pre
    exact ⟨_,Nat.le_refl _,by omega,.tick ⟨q,a.addr,h,by omega⟩ ⟨b,c,h,by omega⟩ rfl⟩
  | @seq p q s i t j u k m n a b x y =>
    obtain ⟨_,e,f,l'⟩ := x (h.push (f:=.next q) True.intro) (by simp only [List.length_cons];omega)
    obtain ⟨_,g,o,r'⟩ := y h (by omega)
    have pre : Inside K (.run s i (.seq p q) l) := ⟨a.bounds.1,a.bounds.2.1,h,by omega⟩
    exact ⟨_,by omega,by omega,(l'.connect r' rfl).push (n:=1) pre rfl⟩
  | @both p q s i t j u k m n a b can x y =>
    obtain ⟨_,e,f,l'⟩ := x (h.push (f:=.also q i) a.bounds.2.1) (by simp only [List.length_cons];omega)
    obtain ⟨_,g,o,r'⟩ := y (h.push (f:=.pair j) a.bounds.2.2.2.1) (by simp only [List.length_cons];omega)
    have pre : Inside K (.run s i (.both p q) l) := ⟨a.bounds.1,a.bounds.2.1,h,by omega⟩
    have post : Inside K (.ret (u.link j k).1 (u.link j k).2 l) := ⟨can.post,can.out,h,by omega⟩
    exact ⟨_,by omega,by omega,((l'.connect r' rfl).pop (n:=1) post rfl).push (n:=1) pre rfl⟩
  | @yes p q z s i t j u k m n a ne b x y =>
    obtain ⟨_,e,f,l'⟩ := x (h.push (f:=.check q z i) a.bounds.2.1) (by simp only [List.length_cons];omega)
    obtain ⟨_,g,o,r'⟩ := y h (by omega)
    have pre : Inside K (.run s i (.test p q z) l) := ⟨a.bounds.1,a.bounds.2.1,h,by omega⟩
    exact ⟨_,by omega,by omega,(l'.connect r' (by simp [tick,ne])).push (n:=1) pre rfl⟩
  | @no p q z s i t j u k m n a eq b x y =>
    obtain ⟨_,e,f,l'⟩ := x (h.push (f:=.check q z i) a.bounds.2.1) (by simp only [List.length_cons];omega)
    obtain ⟨_,g,o,r'⟩ := y h (by omega)
    have pre : Inside K (.run s i (.test p q z) l) := ⟨a.bounds.1,a.bounds.2.1,h,by omega⟩
    exact ⟨_,by omega,by omega,(l'.connect r' (by simp [tick,eq])).push (n:=1) pre rfl⟩
  | @leaf p q s i t j u k m n a ct b x y =>
    obtain ⟨_,e,f,l'⟩ := x (h.push (f:=.enter p q) True.intro) (by simp only [List.length_cons];omega)
    obtain ⟨_,g,o,r'⟩ := y h (by omega)
    have pre : Inside K (.run s i (.walk p q) l) := ⟨a.bounds.1,a.bounds.2.1,h,by omega⟩
    exact ⟨_,by omega,by omega,(l'.connect r' (by simp [tick,ct])).push (n:=6) pre rfl⟩
  | @one p q s i t j u k v z m n d a ct b _ c x y w =>
    obtain ⟨_,e,f,l'⟩ := x (h.push (f:=.enter p q) True.intro) (by simp only [List.length_cons];omega)
    obtain ⟨_,g,o,r'⟩ := y (h.push (f:=.one q (t.frame j)) (a.bounds.2.2.1.frame _))
      (by simp only [List.length_cons];omega)
    obtain ⟨_,g',o',w'⟩ := w h (by omega)
    have pre : Inside K (.run s i (.walk p q) l) := ⟨a.bounds.1,a.bounds.2.1,h,by omega⟩
    have u' := (l'.connect r' (by simp [tick,ct])).connect w' rfl
    exact ⟨_,by omega,by omega,u'.push (n:=6) pre rfl⟩
  | @two p q s i t j u k v z v' z' m n d d' a ct b c _ _ x y w w'' =>
    obtain ⟨_,e,f,l'⟩ := x (h.push (f:=.enter p q) True.intro) (by simp only [List.length_cons];omega)
    have fit := a.bounds.2.2.1
    obtain ⟨_,g,o,r'⟩ := y (h.push (f:=.two p q (t.frame j) (t.second j)) ⟨fit.frame _,fit.second _⟩)
      (by simp only [List.length_cons];omega)
    obtain ⟨_,g',o',w'⟩ := w (h.push (f:=.merge q (t.frame j) k) ⟨fit.frame _,b.bounds.2.2.2.1⟩)
      (by simp only [List.length_cons];omega)
    obtain ⟨_,g'',o'',z''⟩ := w'' h (by omega)
    have pre : Inside K (.run s i (.walk p q) l) := ⟨a.bounds.1,a.bounds.2.1,h,by omega⟩
    have u' := ((l'.connect r' (by simp [tick,ct])).connect w' rfl).connect z'' rfl
    exact ⟨_,by omega,by omega,u'.push (n:=6) pre rfl⟩

theorem Exec.trace (e : Exec K p s i t j n) (r : n ≤ K) :
    ∃ m, n ≤ m ∧ m ≤ 3*n ∧ Trace K p s i t j m :=
  e.path (l:=[]) (by intro z h;contradiction) (by simpa)

end Planar.SCPU.Heap
