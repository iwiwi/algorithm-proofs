module

public import RangeMode.AgBlock

@[expose] public section

namespace RangeMode.AG
open RAM Machine

variable {a : Arena} {p : Program} {pc dest i j : Nat} {r m x y u v : Tape}
  {t k : Nat} {b c : Block}

theorem test_yes (h : r i ≤ r j) (src : p[pc]? = some (.branchLE i j dest)) :
    Trace a p ⟨pc,r,m⟩ ⟨dest,r,m⟩ 1 := by
  have ht : Trace a p ⟨pc,r,m⟩ (exec a.w ⟨pc,r,m⟩ (.branchLE i j dest)) 1 :=
    Trace.step src trivial (EqTo.refl _ _)
  rwa [exec,ite_eq_left h] at ht

theorem test_no (h : r j < r i) (src : p[pc]? = some (.branchLE i j dest)) :
    Trace a p ⟨pc,r,m⟩ ⟨pc+1,r,m⟩ 1 := by
  have ht : Trace a p ⟨pc,r,m⟩ (exec a.w ⟨pc,r,m⟩ (.branchLE i j dest)) 1 :=
    Trace.step src trivial (EqTo.refl _ _)
  rwa [exec,ite_eq_right (Nat.not_le.mpr h)] at ht

theorem Goes.yes (h : r i ≤ r j) (g : Goes a b r m x y t) :
    Goes a (Block.branch i j b c) r m x y (1+t) := by
  intro pc p hs hv
  simp only [Block.branch] at hs ⊢
  have ht := test_yes (a:=a) (m:=m) h hs.left.one
  have he := hs.right.right.right
  rw [c.length] at he
  obtain ⟨k,hk,hb⟩ := g _ p he hv
  simp only [List.length_cons,List.length_nil] at hb
  rw [show pc+(1+(c.len+1)+b.len)=pc+1+c.len+1+b.len by omega]
  exact ⟨1+k,by omega,ht.thenDo hb⟩

theorem Goes.no (h : r j < r i) (g : Goes a c r m x y t) :
    Goes a (Block.branch i j b c) r m x y (1+t+1) := by
  intro pc p hs hv
  simp only [Block.branch] at hs ⊢
  have ht := test_no (a:=a) (m:=m) h hs.left.one
  have he := hs.right.right.left.one
  rw [c.length] at he
  obtain ⟨k,hk,hc⟩ := g _ p hs.right.left hv
  have hj := test_yes (a:=a) (m:=y) (Nat.le_refl (x 0)) he
  rw [show pc+(1+(c.len+1)+b.len)=pc+1+c.len+1+b.len by omega]
  exact ⟨1+k+1,by omega,(ht.thenDo hc).thenDo hj⟩

theorem Goes.done (h : r j ≤ r i) : Goes a (Block.loop i j b) r m r m 1 := by
  intro pc p hs _
  simp only [Block.loop] at hs ⊢
  rw [show pc+(1+b.len+1)=pc+1+b.len+1 by omega]
  exact ⟨1,Nat.le_refl _,test_yes h hs.left.one⟩

theorem Goes.more (h : r i < r j) (g : Goes a b r m x y t)
    (rest : Goes a (Block.loop i j b) x y u v k) :
    Goes a (Block.loop i j b) r m u v (1+t+1+k) := by
  intro pc p hs hv
  have full := hs
  simp only [Block.loop] at hs
  have ht := test_no (a:=a) (m:=m) h hs.left.one
  have he := hs.right.right.one
  rw [b.length] at he
  obtain ⟨d,hd,hc⟩ := g _ p hs.right.left hv
  have hj := test_yes (a:=a) (m:=y) (Nat.le_refl (x 0)) he
  have hr := (ht.thenDo hc).thenDo hj
  obtain ⟨f,hf,hz⟩ := rest _ p full (hr.valid hv)
  exact ⟨1+d+1+f,by omega,hr.thenDo hz⟩

end RangeMode.AG
