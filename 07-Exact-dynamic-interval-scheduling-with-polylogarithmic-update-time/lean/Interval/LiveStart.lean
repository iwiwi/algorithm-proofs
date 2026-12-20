module

public import Interval.LiveEdit

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (finish)
variable {τ : Domain}


def beginEpoch (w : Params) (xs : Pool τ.T) : Transaction τ :=
  let ys := (arrange xs).map finish
  let t := OrderedKeys.Tree.median xs.length ys
  let v := build w none t xs .empty
  ⟨⟨t,[⟨w.w+1,v.patch⟩],dictionary w xs⟩,
    Meter.setup w xs.length ys+v.work,1+v.heap,v.temp⟩

def reset (w : Params) (s : Core τ) : Transaction τ :=
  let z := beginEpoch w (members s.frames)
  ⟨z.core,2*listing s.frames+z.work,z.heap,max z.temp (3*(s.tree.size+1))⟩

variable {w : Params} {X Y : Times τ} {xs : Pool τ.T} {age c : Nat} {s : Core τ}

theorem setup_time {u v m money : Nat}
    (base : u+16*line w ≤ Direct.tariff w*(2+m))
    (buildCost : v ≤ buildTime w (Direct.height w.w) m m c)
    (budget : money+c = 2048*(m+1)) :
    u+v+block w*money ≤ block w*(2100*(m+1)) := by
  have init := Nat.le_trans base (Nat.mul_le_mul_right _
    (show Direct.tariff w ≤ block w by unfold Direct.tariff block; omega))
  have route := Nat.mul_le_mul_right m
    (show 4*Direct.height w.w ≤ block w by unfold Direct.height block line; omega)
  have enough : 2+m+(1+8*min (Direct.height w.w*m) m+c)+m+money ≤ 2100*(m+1) := by omega
  have pay := Nat.mul_le_mul_left (block w) enough
  rw [Nat.mul_add _ _ money,Nat.mul_add _ _ m,Nat.mul_add _ (2+m)] at pay
  unfold buildTime at buildCost
  omega

theorem begin_ok (world : World w X) (known : Seen X xs) (live : Valid w.n xs)
    (narrow : Narrow w) :
    let z := beginEpoch w xs
    ∃ money, Active w X 0 z.core xs money ∧
      z.work + block w*money ≤ block w*(2100*(xs.length+1)) ∧
      z.heap ≤ stackCap w ∧ z.temp ≤ 3*xs.length := by
  obtain ⟨bal,size,zero,axis,fit⟩ := initial_ok known live
  rw [List.append_nil] at fit
  have len := live.2.1
  have short := short_tree w bal (by omega)
  have pm := arrange_perm xs
  have reg := (fit.perm pm.symm).region axis (arrange_order live.1)
  let f : Fresh := fun _ => true
  have prev : older X f (arrange xs) = [] := by simp [older,f]
  have loc : localJobs X f (arrange xs) = arrange xs := by simp [localJobs,f]
  have idx : Index X none (initial xs) (older X f (arrange xs)) .empty := by
    rw [prev]; exact Index.empty ..
  obtain ⟨cl,layer,bill,heap,tmp⟩ := build_ok world reg idx
    (xs:=xs) (by rw [loc]; exact pm.symm) short (Nat.le_refl _) bal
  let b : Frame τ := ⟨w.w+1,(build w none (initial xs) xs .empty).patch⟩
  have stack : Chain X (initial xs) 0 [b] (arrange xs) cl := by
    refine ⟨reg,f,_,cl,0,?_,layer,?_,rfl⟩
    · rw [prev]; exact ⟨nil_region axis,rfl,rfl⟩
    · rw [anchors_length]; exact Nat.le_refl _
  have rank : xs.length ≤ 2^(w.w+1) := by have := w.fits; rw [Nat.pow_succ]; omega
  have layout : Layout w.w 0 [b] := by
    refine ⟨Nat.zero_le _,Nat.le_refl _,?_,True.intro⟩
    simp only [b,Frame.items,layer.here.payload.items (ord_jobs reg.order X f),loc,pm.length_eq]
    exact rank
  have cap := layer.linear reg bal
  rw [size] at cap
  let money := 2048*(xs.length+1)-cl
  have ledger : money+cl = 2048*(xs.length+1) := Nat.sub_add_cancel cap
  have eq : money+cl = account w 0 (initial xs) [b] := by
    simp [account,backing,tilt,size,zero,fund,b,Direct.reserve,ledger]
  have init := Meter.setup_le (ys:=(arrange xs).map finish)
    (by rw [List.length_map,pm.length_eq]) len short
  rw [anchors_length,loc,pm.length_eq] at heap
  have bound := heap.frame (w:=w) (nil_region axis) reg bal (by omega) (r:=w.w+1) (by omega)
  rw [loc,pm.length_eq,size] at bill
  rw [loc,pm.length_eq] at tmp
  refine ⟨money,⟨live,bal,?_,dictionary_ok live,layout,rfl,_,_,stack,pm,eq⟩,
    setup_time init bill ledger,?_,tmp⟩
  · change (initial xs).size ≤ _; omega
  · exact Nat.le_trans bound (layout.grants_le narrow)

theorem reset_ok (active : Active w X age s xs c) (ageLe : age ≤ w.n)
    (world : World w Y) (seen : Seen Y xs) (narrow : Narrow w) :
    let z := reset w s
    ∃ money, Active w Y 0 z.core xs money ∧
      z.work + block w*money ≤ block w*(5000*w.n) ∧
      z.heap ≤ stackCap w ∧ z.temp ≤ 9*w.n := by
  have pm := active.contents
  have v := active.valid
  have valid : Valid w.n (members s.frames) :=
    ⟨(pm.symm.map _).nodup v.1, by rw [pm.length_eq]; exact v.2.1,
      fun _ m => v.2.2 _ (pm.subset m)⟩
  obtain ⟨money,newer,bill,heap,temp⟩ :=
    begin_ok world (fun _ h => seen _ (pm.subset h)) valid narrow
  obtain ⟨p,_,chain,perm,_⟩ := active.ledger
  have cost := chain.listing (active.short ageLe)
  have count := (active.layout.age active.room).2
  have le := v.2.1
  have pos := w.pos
  rw [perm.length_eq] at cost
  rw [pm.length_eq] at bill temp
  have price : 2*listing s.frames ≤ block w*w.n := by
    have unit : 10+2*Direct.factor w.w ≤ block w := by unfold block line Direct.factor; omega
    have pay := Nat.mul_le_mul_right w.n unit
    have localCost := Nat.mul_le_mul_left (Direct.factor w.w) le
    rw [Nat.add_mul,Nat.mul_assoc] at pay
    omega
  refine ⟨money,newer.perm pm,?_,heap,?_⟩
  · have up := Nat.mul_le_mul_left (block w) (show w.n+2100*(xs.length+1) ≤ 5000*w.n by omega)
    rw [Nat.mul_add] at up
    simp only [reset]
    omega
  · have := active.size
    simp only [reset]
    omega

def refresh (s : Core τ) : Transaction τ :=
  let u := evacuate s.tree s.frames
  ⟨⟨s.tree,u.frames,s.slots⟩,u.work,u.heap,u.temp⟩

theorem refresh_ok (active : Active w X age s xs c) (ageLe : age ≤ w.n) (narrow : Narrow w) :
    Active w X age (refresh s).core xs c ∧ (refresh s).work = (refresh s).heap ∧
      (refresh s).heap ≤ 1+stackCap w ∧ (refresh s).temp = 0 := by
  obtain ⟨p,d,chain,perm,eq⟩ := active.ledger
  have size := active.size
  obtain ⟨shr,after,bill,heap,tmp⟩ :=
    evacuate_ok chain active.layout (Nat.zero_le _) active.balanced (by omega)
  obtain ⟨lay,wt,fundEq⟩ := shr.save active.layout
  exact ⟨⟨active.valid,active.balanced,size,active.slots,lay,wt.trans active.room,
    p,d,after,perm,by simp only [refresh,account,fundEq]; exact eq⟩,bill,
    Nat.le_trans heap (Nat.add_le_add_left (active.layout.grants_le narrow) _),tmp⟩

end Interval.Live
