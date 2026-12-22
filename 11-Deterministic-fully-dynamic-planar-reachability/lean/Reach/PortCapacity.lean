module
public import Reach.WagnerSphere

@[expose] public section

/-! Names for ordered incidences. The keys are semantic. Only live
keys receive a bounded address, and surviving keys can retain it. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}

abbrev Key (n : Nat) := Fin n × Fin n
def active (G : Graph n) (e : Key n) := G e.1 e.2
def live (X : Graph n) := active (ground X)

def addresses (X : Graph n) (a : Key n → Nat) :=
  (∀ e, live X e → a e < 6*n) ∧
  ∀ e, live X e → ∀ f, live X f → a e = a f → e = f

def entries (d : Pairs.Raw n) : List (Key n) :=
  (allDarts d.L).map fun z => (d.label (site d.p z),d.label (site d.p (twin z)))

theorem entry_size (d : Pairs.Raw n) : (entries d).length ≤ 6*d.names.length := by
  simp only [entries,Pairs.Raw.names,List.length_map,all_length]
  have := Ports.planar_size d.simple d.order d.sphere d.all
  omega

theorem entries_size (l : List (Pairs.Raw n)) :
    (l.flatMap entries).length ≤ 6*(l.flatMap Pairs.Raw.names).length := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.flatMap_cons,List.length_append]
    have := entry_size d
    omega

theorem fin_capacity {l : List (Fin n)} (t : l.Nodup) : l.length ≤ n := by
  have u : l ⊆ List.finRange n := by
    intro x _
    exact List.mem_iff_getElem.mpr ⟨x.val,by simp,by simp⟩
  simpa using Same.smaller t u

theorem port_capacity (legal : planar X) : size (live X) ≤ 6*n := by
  obtain ⟨l,t,w⟩ := Pairs.planar_surface legal
  have q := entries_size l
  have i := fin_capacity t
  obtain ⟨k,m⟩ := listing (live X)
  have h : k ⊆ l.flatMap entries := by
    intro e g
    have p := (m.2 e).mp g
    obtain ⟨d,u,z,v,b⟩ := (w _ _ p.1).mp p.2
    exact List.mem_flatMap.mpr ⟨_,u,List.mem_map.mpr
      ⟨z,all_slots d.all z,Prod.ext v b⟩⟩
  have := Same.smaller m.1 h
  rw [m.size_eq]; omega

theorem port_list (legal : planar X) :
    ∃ l, Lists (live X) l ∧ l.length ≤ 6*n := by
  obtain ⟨l,t⟩ := listing (live X)
  exact ⟨l,t,t.size_eq ▸ port_capacity legal⟩

theorem allocate {P : PredV (Key n)} {a : Key n → Nat}
    (legal : planar X) (bound : ∀ e, P e → a e < 6*n)
    (sep : ∀ e, P e → ∀ f, P f → a e = a f → e = f) :
    ∃ b, addresses X b ∧ ∀ e, live X e → P e → b e = a e := by
  obtain ⟨l,t,q⟩ := port_list legal
  obtain ⟨b,d,v⟩ := Naming.slots_complete (P:=P) (f:=a) q
    (fun _ _ => bound _) (fun _ _ u _ _ => sep _ u _)
  exact ⟨b,⟨fun e g => d.small _ ((t.2 _).mpr g),
    fun e m f w => d.inj _ ((t.2 _).mpr m) _ ((t.2 _).mpr w)⟩,
    fun e m => v _ ((t.2 _).mpr m)⟩

theorem initial_addresses (legal : planar X) : ∃ b, addresses X b := by
  obtain ⟨b,t,_⟩ := allocate (P:=fun _ => False) (a:=fun _ => 0) legal
    (fun _ f => f.elim) (fun _ f => f.elim)
  exact ⟨b,t⟩

theorem keep_addresses {a : Key n → Nat} (old : addresses X a) (legal : planar Y) :
    ∃ b, addresses Y b ∧ ∀ e, live X e → live Y e → a e = b e := by
  obtain ⟨b,t,u⟩ := allocate legal old.1 old.2
  exact ⟨b,t,fun e i j => (u _ j i).symm⟩

end Reach.Rotation
