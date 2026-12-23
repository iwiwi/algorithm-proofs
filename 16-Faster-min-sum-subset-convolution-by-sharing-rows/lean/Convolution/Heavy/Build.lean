module

public import Convolution.Heavy.Filter

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Storing lists by output mask. The group instruction retains the
order within each row and sees each output mask once as a block. -/

namespace MSSC.Heavy

def records (r : Rows) (s : Mask) := (r s).map (fun a => (s,a))

theorem ungroup {l : List Mask} (h : l.Nodup) (r : Rows) (s : Mask) :
    group (l.flatMap (records r)) s = if s ∈ l then r s else [] := by
  induction l with
  | nil => simp [group]
  | cons t l ih =>
    obtain ⟨ht,h⟩ := List.nodup_cons.mp h
    have e := ih h
    rw [List.flatMap_cons]
    unfold group at e ⊢
    rw [List.filter_append,List.map_append,e]
    by_cases g : t=s
    · subst t
      simp [records,List.filter_map,Function.comp_def,ht]
    · simp [records,List.filter_map,Function.comp_def,g,Ne.symm g]

variable {A I : Type} [Model A] {n b d : I → Nat} {x : I → A} {r : I → Rows}
    {t : I → Mask → Nat} {q : I → Digit}

def build (hd : Param n x d)
    (hn : Within n (fun i => 2^d i) b)
    (hc : Within n (fun i => mass (cube (d i)) (t i)) b)
    (hr : Batch (fun p : Wide.Point d => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => r p.1 p.2.val) (fun p => t p.1 p.2.val)) :
    Work n x (fun i => restrict (d i) (r i)) b := by
  let c i := cube (d i)
  have g : Batch (fun p : Wide.Point d => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => records (r p.1) p.2.val) (fun p => t p.1 p.2.val) :=
    hr.map (f:=fun (p : Wide.Point d) (a : Item) => (p.2.val,a)) ((Fast.id _).fst.snd.pair (Fast.id _).snd)
  have z := ((hd.fast.cube hd.poly).grow hn).flat (f:=fun i => records (r i)) (w:=t) g hc
  apply (z.group ?_).change
  · intro i; funext s
    exact ungroup (nodup_cube _) (r i) s
  · apply (ShortRows.cube hd.poly).pull Sigma.fst |>.at_mem
    intro p
    obtain ⟨a,ha,e⟩ := List.mem_flatMap.mp p.2.property
    obtain ⟨_,_,he⟩ := List.mem_map.mp e
    exact (congrArg Prod.fst he).symm ▸ ha

namespace Active

def filterRows {z : I → Table} {u : I → Rows} (h : Active n x q r)
    (f : Target n x q z)
    (code : Tests (fun p : Wide.Point (dim q) => n p.1)
      (fun p => ((x p.1,(q p.1).reduced (z p.1)),p.2.val))
      (fun p => q p.1) (fun p => p.2.val) (fun p => r p.1 p.2.val) (fun p => z p.1) →
      Batch (fun p : Wide.Point (dim q) => n p.1)
        (fun p => ((x p.1,(q p.1).reduced (z p.1)),p.2.val))
        (fun p => u p.1 p.2.val) (fun p => (r p.1 p.2.val).length)) :
    Act n (speed q) x (fun i => restrict (q i).n (u i)) (fee q r) := by
  obtain ⟨g,hs⟩ := f.run
  let y i := (q i).reduced (z i)
  have a := h.attach y
  apply (g.budget h.baseFee).saveLocal
  apply build (t:=fun i s => (r i s).length) a.data.dimension h.masksFee h.volumeFee
  exact code ⟨a.row,(Fast.id _).fst.snd,hs.reindex Sigma.fst,fun _ => f.bound _⟩

def thin (h : Active n x q r) :
    Act n (speed q) x (fun i => (q i).thin (r i)) (fee q r) := by
  let z i := (q i).anchor (r i)
  have a := h.attach z
  have v : Target n (fun i => (x i,z i)) q z :=
    ⟨a.data,(Fast.id _).snd,fun _ => Digit.anchor_bound (h.full _)⟩
  exact h.centers.save (a.filterRows (u:=fun i s => shrink (r i s) (q i).val (z i s)) v Tests.thin)

def next (h : Active n x q r) (hp : Fast n x (fun i => (q i).best (r i))) :
    Act n (speed q) x (fun i => (q i).next (r i)) (fee q r) := by
  have v : Target n x q (fun i => (q i).best (r i)) :=
    ⟨h.data,hp,fun _ => Digit.best_bound (h.full _)⟩
  exact h.filterRows (u:=fun i s => (r i s).flatMap ((q i).keep ((q i).best (r i) s))) v Tests.next

end Active
end MSSC.Heavy
