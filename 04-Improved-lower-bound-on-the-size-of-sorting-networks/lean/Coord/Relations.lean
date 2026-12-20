module

public import Coord.Prices

/-! # Price identities at births -/
@[expose] public section
namespace Cells
open SplineCore SplinePotential Kind

private theorem zero_line (k : Kind) (hf : ∀ i, k.height i = 0) (x : Rat) :
    linear k.entry k.m x = 0 := by
  unfold linear line mix entry; simp only [hf]; grind

theorem zero_price (p : Rat) : zero.price p = 0 := by
  rw [price,zero_line _ (fun _ => rfl)]; simp only [weight]; grind

theorem pool_price (p : Rat) : pool.price p = h p := by
  have e : pool.norm p = p := by simp only [norm,offset,span]; grind
  rw [price,zero_line _ (fun _ => rfl),e]; simp only [weight]; grind

theorem arbitrary_price (p : Rat) :
    arbitrary.price p = h p / 2 + linear arbitrary.entry 40 (40*p) := by
  have e : arbitrary.norm p = p := by simp only [norm,offset,span]; grind
  rw [price,coord,e]; simp only [weight,m]; grind

private theorem check_antisym :
    (List.range 41).all (fun i => arbitrary.height i + arbitrary.height (40-i) == 2422600000) = true :=
  by decide +kernel

theorem entry_antisym {i j : Nat} (hij : i + j = 40) :
    arbitrary.entry i + arbitrary.entry j = 24226/10000 := by
  have h := List.all_eq_true.mp check_antisym i (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq, show 40-i=j by omega] at h
  have hr := congrArg (fun z : Nat => (z : Rat)) h
  simp only [Rat.natCast_add] at hr
  unfold entry; grind

theorem pair_arbitrary {p : Rat} (hp : unit p) :
    arbitrary.price p + arbitrary.price (1-p) = 1 + 7113/5000 + h p := by
  rw [arbitrary_price,arbitrary_price,h_symm hp.1 hp.2]
  let i := pick 40 (40*p)
  let j := 39-i
  have hi : slice 40 i (40*p) := pick_spec (by decide) (by have := hp.1; grind) (by have := hp.2; grind)
  have hij : i+(j+1)=40 := by have := hi.1; dsimp only [j]; omega
  have hij' : i+1+j=40 := by omega
  have he : (i : Rat) + (j : Rat) = 39 := by
    have h := congrArg (fun z : Nat => (z : Rat)) hij; simp only [Rat.natCast_add] at h; grind
  have hj : slice 40 j (40*(1-p)) := ⟨by omega,by have := hi.2; grind,by have := hi.2; grind⟩
  rw [hi.does, hj.does]
  have hu := entry_antisym hij
  have hv := entry_antisym hij'
  unfold line mix; grind

private theorem promoted_shift (x : Rat) :
    linear promoted.entry 40 x = linear arbitrary.entry 40 x + 660494916/1000000000 := by
  have hf : ∀ i, promoted.entry i = arbitrary.entry i + 660494916/1000000000 := fun i => by
    simp only [entry,height,Rat.natCast_add]; grind
  simp only [linear,line,mix,hf]
  grind

theorem promoted_price (p : Rat) :
    promoted.price p = arbitrary.price ((1000*p-533)/467) + 660494916/1000000000 := by
  rw [arbitrary_price,price]
  have hn : promoted.norm p = (1000*p-533)/467 := by simp only [norm,offset,span]; grind
  have hc : promoted.coord p = 40*((1000*p-533)/467) := by rw [coord,hn]; simp only [m]; grind
  rw [hn,hc]; simp only [weight,m,promoted_shift]; grind

theorem natural_X (p : Rat) : Kind.cond.price ((450+130*p)/1000) =
    linear Kind.cond.entry 13 (13*p) := by
  have hc : Kind.cond.coord ((450+130*p)/1000) = 13*p := by simp only [coord,norm,span,offset,m]; grind
  rw [price,hc]; simp only [weight,m]; grind

private theorem check_D : (List.range 14).all (fun i =>
    newX.height i + Kind.cond.height i == 2000000000) = true := by decide +kernel

theorem entry_X {i : Nat} (hi : i ≤ 13) : newX.entry i + Kind.cond.entry i = 2 := by
  have h := List.all_eq_true.mp check_D i (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq] at h
  have hr := congrArg (fun z : Nat => (z : Rat)) h
  simp only [Rat.natCast_add] at hr
  unfold entry; grind

theorem birth_X {p : Rat} (hp : unit p) :
    newX.price p + Kind.cond.price ((450+130*p)/1000) = h p + 2 := by
  have he : newX.norm p = p := by simp only [norm,span,offset]; grind
  have hc : newX.coord p = 13*p := by rw [coord,he]; simp only [m]; grind
  have hi : slice 13 (pick 13 (13*p)) (13*p) :=
    pick_spec (by decide) (by have := hp.1; grind) (by have := hp.2; grind)
  have h1 := entry_X (Nat.le_of_lt hi.1)
  have h2 := entry_X (show pick 13 (13*p)+1 ≤ 13 from hi.1)
  rw [natural_X,price,hc,he]
  simp only [weight,m,linear,line,mix]
  grind

end Cells
