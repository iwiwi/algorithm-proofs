module

public import Convolution.Heavy.Tape

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Rating an entry requires only its residue at each prime, never a
fresh division of the long digit tables. -/

namespace MSSC.Heavy

abbrev counts {I : Type} (q : I → Digit) (l : I → List Item) :=
  fun i => hist (q i).w (l i) (q i).val

variable {A I : Type} [Model A] {n p : I → Nat} {x : I → A}
    {v : I → Int} {z : I → Histogram} {q : I → Digit} {s : I → Mask}
    {a : I → Item} {l : I → List Item}

theorem down (b p : Int) : (b%p-1)%p = (b-1)%p := by
  rw [Int.sub_emod,Int.sub_emod b 1,Int.emod_emod]

theorem up (b p : Int) : (b%p+1)%p = (b+1)%p := by
  rw [Int.add_emod,Int.add_emod b 1,Int.emod_emod]

def lookupCode (h : Fast n x z) (hz : ShortTable n z) (h₁ : Known n x p)
    (hp : ∀ i, 0 < (p i:Int)) (g : Known n x (fun i => v i % (p i:Int))) :
    Known n x (fun i => lookup (z i) (v i) (p i)) := by
  have l := (((g.isub (.int _ 1)).imod h₁.cast hp).change
    (v':=fun i => (v i-1) % (p i:Int)) fun i => down ..)
  have r := (((g.iadd (.int _ 1)).imod h₁.cast hp).change
    (v':=fun i => (v i+1) % (p i:Int)) fun i => up ..)
  exact ((h.read hz (h₁.pair l)).iadd (h.read hz (h₁.pair g))).iadd (h.read hz (h₁.pair r))

namespace Row

def trial (h : Row n x q s l) (hp : Fast n x (poolOf q))
    (hl : Known n x (fun i => (l i).length)) (hc : Fast n x (fun i => (q i).cache))
    (hd : Fast n x (counts q l)) (ht : ShortTable n (counts q l)) (ha : Known n x a)
    (hm : ∀ i, a i ∈ l i) :
    Work n x (fun i => pass (q i).w (l i) (q i).val (a i)) (width q) := by
  let t := poolOf q
  let k i := (q i).val (a i)
  let r i := rating (q i).w (l i) (q i).val (k i)
  have p := h.data.short.arg x
  have u := residue (s:=fun z : AtList t => s z.1) (hc.member t) p
    (fun z => z.2.property) (ha.member t)
    (fun _ => h.valid _) (fun _ => h.eligible _ _ (hm _))
  have g := lookupCode (v:=fun z : AtList t => k z.1) (hd.member t)
    (ht.pull Sigma.fst) p (fun z => by have := (prime z.2.property).pos; omega) u
  have score : Work n x (fun i => (r i:Int)) (width q) :=
    (((Batch.fast hp).grow h.data.count).total (f:=fun i => lookup (counts q l i) (k i))
      h.data.wid.small g).change (fun i => hist_score ..)
  have hs : Small n r := (h.small.mul (.const 3)).le fun _ => rating_bound ..
  apply score.keep.finish
  let X i := (x i,(r i:Int))
  have a' := ((Fast.id (n:=n) X).snd.see hs.cast).toNat
  apply ((hl.attach _).le ((Known.nat _ 2).mul a')).change
  intro i; simp [pass,X,r,k]

def screen (h : Row n x q s l) (hp : Fast n x (poolOf q))
    (hl : Known n x (fun i => (l i).length)) (hc : Fast n x (fun i => (q i).cache))
    (hd : Fast n x (counts q l)) (ht : ShortTable n (counts q l)) :
    Screen n (speed q) (fun i => lanes (q i).n) x l
      (fun i => pass (q i).w (l i) (q i).val) := by
  have a := (h.member l).trial (hp.member l) (hl.member l) (hc.member l)
    (hd.member l) (ht.pull Sigma.fst) (h.short.arg x) (fun z => z.2.property)
  exact ⟨fun _ => lanes_pos _,fun _ => Nat.le_trans (serial_le _) (Nat.le_succ _),h.get,h.short,
    a.weaken fun _ => Nat.le_of_eq (h.data.wide _)⟩

end Row
end MSSC.Heavy
