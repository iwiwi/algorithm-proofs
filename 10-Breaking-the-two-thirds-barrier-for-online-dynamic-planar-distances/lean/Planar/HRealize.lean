module
public import Planar.HExec

@[expose] public section

namespace Planar.SCPU.Heap
open Cell

variable {K i m : Nat} {s : Store} {w : Names} {p : Cmd} {x y : Cell}

set_option maxHeartbeats 1600000 in
theorem realize (r : Run p x y m) (v : Ptr w i x) (h : Room K s w (6*m)) :
    ∃ t j q, Exec K p s i t j m ∧ Growth K s w t q (6*m) ∧ Ptr q j y := by
  induction r generalizing i s w with
  | op f =>
    obtain ⟨⟨q,d,u⟩,a⟩ := h.act v f
    have z := Exec.op f a (d.ok.fits (Nat.le_trans d.load h.2)) (u.addr d.ok)
    rw [v.price h.1] at z
    exact ⟨_,_,_,z,d,u⟩
  | seq _ _ l r =>
    obtain ⟨t,j,q,a,d,u⟩ := l v (h.less (by omega))
    obtain ⟨o,k,g,b,f,c⟩ := r u (h.after d (by omega))
    exact ⟨_,_,_,a.seq b,(d.thenDo f).atMost (by omega),c⟩
  | both _ _ l r =>
    obtain ⟨t,j,q,a,d,u⟩ := l v (h.less (by omega))
    obtain ⟨o,k,g,b,f,c⟩ := r (d.lift v) (h.after d (by omega))
    have z := d.thenDo f
    have e : Room K o g 3 := h.after z (by omega)
    obtain ⟨g',d',u'⟩ := e.link (f.lift u) c
    exact ⟨_,_,_,a.both b (e.can_link (f.lift u) c),(z.thenDo d').atMost (by omega),u'⟩
  | yes _ f _ l r =>
    obtain ⟨t,j,q,a,d,u⟩ := l v (h.less (by omega))
    obtain ⟨o,k,g,b,z,c⟩ := r (d.lift v) (h.after d (by omega))
    have ne : j ≠ 0 := by rw [←u.empty d.ok] at f;simpa using f
    exact ⟨_,_,_,a.yes ne b,(d.thenDo z).atMost (by omega),c⟩
  | no _ f _ l r =>
    obtain ⟨t,j,q,a,d,u⟩ := l v (h.less (by omega))
    obtain ⟨o,k,g,b,z,c⟩ := r (d.lift v) (h.after d (by omega))
    have eq : j = 0 := by rw [←u.empty d.ok] at f;simpa using f
    exact ⟨_,_,_,a.no eq b,(d.thenDo z).atMost (by omega),c⟩
  | leaf _ _ l r =>
    obtain ⟨t,j,q,a,d,u⟩ := l v (h.less (by omega))
    obtain ⟨o,k,g,b,f,c⟩ := r u (h.after d (by omega))
    exact ⟨_,_,_,a.leaf (u.leaf d.ok) b,(d.thenDo f).atMost (by omega),c⟩
  | one _ _ _ e l r =>
    obtain ⟨t,j,q,a,d,u⟩ := e v (h.less (by omega))
    obtain ⟨ec,x,y⟩ := u.one d.ok
    obtain ⟨o,k,g,b,f,c⟩ := l y (h.after d (by omega))
    have z := d.thenDo f
    have m : Room K o g 6 := h.after z (by omega)
    obtain ⟨⟨g',d',u'⟩,s'⟩ := m.single (f.lift x) c
    have z' := z.thenDo d'
    obtain ⟨o',k',g'',b',f',c'⟩ := r u' (h.after z' (by omega))
    exact ⟨_,_,_,a.one ec b s' b',(z'.thenDo f').atMost (by omega),c'⟩
  | two _ _ _ _ e l r m =>
    obtain ⟨t,j,q,a,d,u⟩ := e v (h.less (by omega))
    obtain ⟨ec,x,y,y'⟩ := u.two d.ok
    obtain ⟨o,k,g,b,f,c⟩ := l y (h.after d (by omega))
    have z := d.thenDo f
    obtain ⟨o',k',g',b',f',c'⟩ := r (f.lift y') (h.after z (by omega))
    have z' := z.thenDo f'
    have w' : Room K o' g' 9 := h.after z' (by omega)
    obtain ⟨⟨g'',d',u'⟩,s'⟩ := w'.double (f'.lift (f.lift x)) (f'.lift c) c'
    have z'' := z'.thenDo d'
    obtain ⟨o'',k'',q',b'',f'',c''⟩ := m u' (h.after z'' (by omega))
    exact ⟨_,_,_,a.two ec b b' s' b'',(z''.thenDo f'').atMost (by omega),c''⟩

end Planar.SCPU.Heap
