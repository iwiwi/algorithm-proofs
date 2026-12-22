module
public import Planar.HEval

@[expose] public section

namespace Planar.SCPU.Heap
open Cell

namespace Feed

def arg (root : Cell) : Feed → Cell
  | .tape x => x
  | .pair i j => args root i j
end Feed

variable {K P i m : Nat} {s : Store} {p : Names} {cmd : Cmd} {x y : Cell}
    {f : Feed} {a : Bool} {r : Receipt}

theorem SafeCall.executed (h : SafeCall K cmd s f a r) : call K cmd s f a = some r := by
  obtain ⟨_,_,_,_,_,t,_,_,b,_,_,_,g⟩ := h.inner
  simp only [call,t.eval b,g]

theorem SafeCall.unique {q : Receipt} (h : SafeCall K cmd s f a r)
    (g : SafeCall K cmd s f a q) : r = q :=
  Option.some.inj (h.executed.symm.trans g.executed)

theorem Room.loadFeed (v : Ptr p s.root x) (h : Room K s p f.price) :
    Builds K s p f.price (f.load s) (f.arg x) ∧ f.safe K s := by
  cases f with
  | tape => exact h.embed
  | pair => exact h.input v

def returned (a : Bool) (y : Cell) := if a then y.value else 0
def stored (a : Bool) (x y : Cell) := if a then x else y

set_option maxHeartbeats 1000000 in
theorem Live.run (l : Live K P s x) (b : K = capacity P)
    (r : Run cmd (f.arg x) y m) (g : arena [] (stored a x y) P)
    (e : f.price ≤ P) (d : m ≤ P) (w : bits (returned a y) ≤ P) :
    ∃ z, SafeCall K cmd s f a z ∧ z.cost ≤ 21*m + 2*f.price + bits (returned a y) + 3 ∧
      z.result = returned a y ∧ Live K P z.heap (stored a x y) := by
  unfold capacity at b
  obtain ⟨p,h,v,u⟩ := l
  have room : Room K s p (f.price + 6*m) := ⟨h,by omega⟩
  obtain ⟨⟨q,d₀,j⟩,safe⟩ := (room.less (Nat.le_add_right ..)).loadFeed v
  obtain ⟨t,k,t',ex,d₁,k'⟩ := realize r j (room.after d₀ (Nat.le_refl _))
  obtain ⟨c,n,o,a'⟩ := ex.trace (by omega)
  have z := (d₀.thenDo d₁).atMost (show f.price+6*m ≤ burn f c by unfold burn;omega)
  have obj : Ptr t' (if a then t.root else k) (stored a x y) := by
    cases a with
    | false => exact k'
    | true => simp only [ite_true,z.root];exact z.lift v
  have val : (if a then t.read K k else 0) = returned a y := by
    rw [k'.read z.ok];rfl
  let out := publish K f a t k c
  have alive : Live K P out.heap (stored a x y) := z.commit u obj g
  have cost : out.cost ≤ 21*m + 2*f.price + bits (returned a y) + 3 := by
    unfold out publish;dsimp only;rw [val];unfold bill burn;omega
  refine ⟨out,⟨room.fits,safe,by omega,alive.fits (by omega),?_⟩,cost,val,alive⟩
  have k0 : burn f c + 1 ≤ K := by unfold burn;omega
  have k1 : load t t' + 1 ≤ K := by have := z.load;unfold burn at *;omega
  exact ⟨t,k,m,c,ex,a',n,o,by omega,fun _ => k'.readable z.ok,k0,
    fun j _ => z.ok.commit_prefix obj k1 j,rfl⟩

end Planar.SCPU.Heap
