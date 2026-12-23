module

public import Diameter.Seeded

@[expose] public section

namespace Diameter.Seeded

open Planar.QCircuit

variable {V : Type} {G : Graph V} {s : Seed V} {x y : V}
  {a b c : Int} {n : Nat} {d : V → Int}

def decode (n : Nat) (a : Int) := a / (n+1 : Nat)

theorem chain (p : Labels (scaled n G) (biased n s) d) (x : V) :
    ∃ a xs, Candidate G s x a ∧ (xs : List V).Nodup ∧
    (∀ y ∈ xs, d y ≤ d x) ∧ 0 < xs.length ∧
    d x = a * (n+1 : Nat) + xs.length - 1 := by
  induction x using WellFounded.induction (measure fun y => (d y).toNat).wf with
  | h x ih =>
  rcases p.link x with e|⟨y,_,⟨c,u,rfl⟩,l,eq⟩
  · obtain ⟨a,m,b⟩ := Option.map_eq_some_iff.mp e
    exact ⟨a,[x],seed m,by simp,by simp,by simp,by simp [←b]⟩
  have gt : (d y).toNat < (d x).toNat := by have := p.nonneg y; omega
  obtain ⟨a,xs,q,m,t,len,h⟩ := ih y gt
  refine ⟨a+c,x::xs,more q u,List.nodup_cons.mpr
    ⟨fun inList => Int.not_le_of_gt l (t _ inList),m⟩,?_,by simp,?_⟩
  · intro z hit
    rcases List.mem_cons.mp hit with rfl|r
    · exact Int.le_refl _
    exact Int.le_trans (t z r) (Int.le_of_lt l)
  rw [Int.add_mul,List.length_cons]
  omega

theorem quotient {j : Nat} (lt : j < n+1) (eq : a = b*(n+1 : Nat) + j) :
    decode n a = b := by
  rw [decode,eq,Int.add_comm,Int.add_mul_ediv_right _ _ (by omega),
    Int.ediv_eq_zero_of_lt (by omega) (by omega),Int.zero_add]

theorem parts (I : Index V n) (p : Labels (scaled n G) (biased n s) d) (x : V) :
    Candidate G s x (decode n (d x)) ∧ ∃ j : Nat, j < n ∧
      d x = decode n (d x)*(n+1 : Nat)+j := by
  obtain ⟨a,xs,b,nd,_,pos,eq⟩ := chain p x
  have u := nd.length_le_of_subset (show xs ⊆ I.list from fun _ _ => I.all _)
  rw [I.length] at u
  have exact : d x = a*(n+1 : Nat) + (↑(xs.length-1) : Int) := by omega
  rw [quotient (by omega : xs.length-1 < n+1) exact]
  exact ⟨b,_,by omega,exact⟩

theorem decode_mono {a b c : Int} {j t : Nat}
    (eq : a = decode n a * (n+1 : Nat)+j) (step : a ≤ b * (n+1 : Nat)+c)
    (small : c ≤ t) (lim : t ≤ n) : decode n a ≤ b := by
  apply Int.le_of_not_gt
  intro no
  have h := Int.mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt no)
    (Int.natCast_nonneg (n+1))
  rw [Int.add_mul,Int.one_mul] at h
  omega

theorem unbias (I : Index V n) (p : Labels (scaled n G) (biased n s) d) (x : V) :
    Best G s x (decode n (d x)) := by
  refine ⟨(parts I p x).1,?_⟩
  rintro _ ⟨y,c,l,h,u,rfl⟩
  apply u.snoc_induction (fun z a => decode n (d z) ≤ c+a)
  · have t := p.start y (c * (n+1 : Nat)) (by simp [biased,h])
    obtain ⟨_,_,eq⟩ := (parts I p y).2
    rw [Int.add_zero]
    exact decode_mono (c:=0) (t:=0) eq (by simpa using t) (by simp) (Nat.zero_le _)
  intro x z a b prev edge
  have t := p.move x z _ ⟨b,edge,rfl⟩
  obtain ⟨j,small,start⟩ := (parts I p x).2
  obtain ⟨_,_,eq⟩ := (parts I p z).2
  have bound : decode n (d z) ≤ decode n (d x)+b := by
    apply decode_mono (c:=(j : Int)+1) (t:=j+1) eq _ (by omega) (by omega)
    rw [Int.add_mul]
    omega
  omega

end Diameter.Seeded
