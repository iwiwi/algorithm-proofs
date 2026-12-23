module
public import Two.Frontier.Sweep

@[expose] public section
namespace Two.Machine
open Cell

abbrev commands (I : Type) := fun (_ : I) => Edit.bytes

def GroveRead.sweep {I : Type} {D : Context I} {s : I → Dimensions} {g : I → Grove}
    {l : I → List Edit} {m : I → Nat} (v : GroveRead D s g)
    (u : ∀ i, (s i).Editable (l i)) (h : ∀ i, (s i).room ((g i).age+(l i).length))
    (r : Stream 3 D m l (commands I)) (q : Budget D m (fun i => (g i).total (s i) (l i))) :
    Work 3 D m (fun i => ((g i).sweep (s i) (l i)).bytes (s i)) := by
  let state := fun i xs => (g i).sweep (s i) xs
  let acc := fun i xs => (state i xs).bytes (s i)
  let price := fun i xs => (state i xs).cost (s i)
  apply Work.pay (acc:=acc) price r.read ((v.read.raiseTo 3).weaken r.read.pos) _ q
  have a := Access.item D l (commands I) acc
  let E := foldEnv D l (commands I) acc
  have room (j : Item l) : (s j.i).room ((g j.i).age+j.l.length+1) := by
    apply (h j.i).sub
    have e := congrArg List.length j.eq
    simp only [List.length_append,List.length_cons] at e; omega
  have p (j : Item l) := (v.good j.i).sweep ((u j.i).sub
    (r:=j.l) (by rw [j.eq]; exact List.subset_append_left ..)) ((room j).sub (Nat.le_succ _))
  have z : GroveRead E (fun j => s j.i) (fun j => state j.i j.l) := by
    exact ⟨v.scheme.atCtx a,fun j => (p j).1,foldEnv.value ..⟩
  have w : EditRead 1 E (fun j => (s j.i).P) Item.x :=
    ⟨z.scheme.per,fun j => u j.i j.x j.mem,foldEnv.item ..⟩
  unfold delta
  simp only [acc,price,state,Grove.sweep_snoc]
  exact z.update w (by intro j; rw [Grove.sweepAge]; exact room j)

end Two.Machine
