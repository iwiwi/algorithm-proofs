module

public import Diameter.ClusterShape

@[expose] public section

namespace Diameter.Cluster
open Planar.QCircuit

variable {D F : Type} {P : Ports D} {xs ys zs : List (Row D F)}
    {x y z : Row D F} {v : D → Int} {w : D → Meter Int} {d e o : D} {h fee : Nat}
    {f : F}

structure Fuse (P : Ports D) (x y z : Row D F) : Prop where
  small : x.rim.length ≤ 2
  pair : ∃ d ds es, x.rim = d::ds ∧ (y.rim.Perm (P.rev d::es)) ∧
    z.rim = ds++es
  plan : z.plan = .branch x.rim x.plan y.plan

theorem add_append (l r : List D) (v : D → Int) : add (l++r) v = add l v + add r v := by
  induction l with
  | nil => change add r v = 0 + _; omega
  | cons d l ih => rw [List.cons_append,cons,cons,ih,Int.add_assoc]

namespace Fuse

variable (a : Fuse P x y z)

include a

theorem perm : ∃ d, (x.rim ++ y.rim).Perm (d::P.rev d::z.rim) := by
  obtain ⟨d,ds,es,l,b,r⟩ := a.pair
  rw [l,r,List.cons_append]
  exact ⟨d,.cons _ ((b.append_left ds).trans List.perm_middle)⟩

theorem sizes : z.rim.length + 2 = x.rim.length + y.rim.length := by
  obtain ⟨_,p⟩ := a.perm
  have := p.length_eq
  simp only [List.length_append,List.length_cons] at this
  omega

theorem short (l : budget x.plan ≤ h) (r : budget y.plan ≤ h) : budget z.plan ≤ h+3 := by
  have := a.small
  rw [a.plan,budget]
  omega

theorem total (sk : Balanced P v) : score v z = score v x + score v y := by
  obtain ⟨d,p⟩ := a.perm
  have := add_perm p v
  rw [add_append,cons,cons,sk] at this
  unfold score
  omega

theorem unit (sk : Balanced P v) (one : mass v (x::y::xs) = 1) :
    mass v (z::xs) = 1 ∧
    (score v z ≠ 0 ↔ score v x ≠ 0 ∨ score v y ≠ 0) := by
  rw [mass_cons,mass_cons] at one
  rw [mass_cons,a.total sk]
  split at one <;> split at one <;> split <;> omega

theorem hits (read : reads w v fee) (sk : Balanced P v) (ok : Hits w v f (x::y::xs)) :
    Hits w v f (z::xs) := by
  obtain ⟨one,test⟩ := a.unit sk ok.1
  refine ⟨one,fun t ht hit => ?_⟩
  rcases List.mem_cons.mp ht with rfl|ht
  · obtain ⟨eq,_⟩ := evaluate_spec read x.rim
    rw [a.plan,trace,Meter.add_out,eq]
    split
    next zero =>
      exact ok.2 y (.tail _ (.head _)) ((test.mp hit).resolve_left (fun h => h zero))
    next nonzero => exact ok.2 x (.head _) nonzero
  exact ok.2 t (.tail _ (.tail _ ht)) hit

theorem iso (ok : Isolated P (x::y::xs)) : Isolated P (z::xs) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · obtain ⟨u,bal,one,hit⟩ := ok x (.head _)
    obtain ⟨size,eq⟩ := a.unit bal one
    exact ⟨u,bal,size,eq.mpr (.inl hit)⟩
  obtain ⟨u,bal,one,hit⟩ := ok t (.tail _ (.tail _ ht))
  exact ⟨u,bal,(a.unit bal one).1,hit⟩

theorem valid (proper : Proper P h) (ok : Valid P o (x::y::xs)) :
    Valid P o (z::xs) := by
  obtain ⟨d,p⟩ := a.perm
  have q : (darts (x::y::xs)).Perm (d::P.rev d::darts (z::xs)) := by
    rw [darts_cons,darts_cons,darts_cons,←List.append_assoc]
    exact p.append_right (darts xs)
  have uniq := q.nodup_iff.mp ok.unique
  simp only [List.nodup_cons,List.mem_cons,not_or] at uniq
  refine ⟨?_,?_,uniq.2.2,?_,a.iso ok.isolate⟩
  · intro i m
    rcases List.mem_cons.mp m with rfl|tail
    · have := a.sizes
      have := a.small
      have := ok.bound y (.tail _ (.head _))
      omega
    exact ok.bound _ (.tail _ (.tail _ tail))
  · have := ok.sparse
    rw [q.length_eq] at this
    simp only [List.length_cons] at this ⊢
    omega
  intro e m
  have old := ok.mate e (q.mem_iff.mpr (.tail _ (.tail _ m)))
  refine old.imp_left (fun u => ?_)
  rcases List.mem_cons.mp (q.mem_iff.mp u) with eq|p
  · have id : e = P.rev d := by rw [←proper.reverse e,eq]
    exact (uniq.2.1 (id ▸ m)).elim
  rcases List.mem_cons.mp p with eq|hit
  · have id : e = d := by rw [←proper.reverse e,eq,proper.reverse]
    exact (uniq.1.2 (id ▸ m)).elim
  exact hit

end Fuse
end Diameter.Cluster
