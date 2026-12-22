module
public import Planar.SMixed

@[expose] public section

noncomputable section
namespace Planar.SCPU.Shore
open Cell QCircuit QCircuit.Layout QPiece QSettle QFast
open scoped Classical

variable (a : Shore) (u : a.U) (p : a.R → Prop) (s v : a.V)

def priceAt (s v : a.V) (x : a.R) :=
  a.price s (a.join u (a.addr x)) + a.price (a.join u (a.addr x)) v

def detour := Minimum.fold a.d.ceiling (a.priceAt u s v) (a.sites u)
def oneHop := Minimum.fold a.d.ceiling (a.d.direct (a.warm u p) s) (a.groupAt u p v)
def seed := if v = s then 0 else min (a.oneHop u p s v) (a.detour u s v)

def job := a.d.network a.d.closed (a.unknown u p) (fun v c => a.seed u p s v = c)
def names := (a.targets u p).map a.addr
def recovered := sparse a.d.b.a.v (fun v => nat (a.price s v)) (a.vertices u p)

theorem seed_bound : a.seed u p s v ≤ a.d.ceiling := by
  rw [seed]
  split
  · exact Nat.zero_le _
  exact Nat.le_trans (Nat.min_le_left ..) (Minimum.capped ..)

theorem lower (m : s ∈ a.points u) : a.price s v ≤ a.seed u p s v := by
  have b := a.ceiling v s
  rw [seed]
  split
  · rename_i h;subst v;exact Nat.le_of_eq (a.d.b.model.E.zero _)
  rw [Nat.le_min];constructor
  · apply Minimum.limit b
    intro x k
    rw [←((a.group_iff ..).mp k).2]
    exact a.d.direct_ok _ _ _ (a.plain u s m)
  · apply Minimum.limit b
    intro x _
    exact a.d.b.model.E.triangle ..

theorem incoming (m : s ∈ a.points u) (e : a.d.C.Link)
    (out : ¬a.unknown u p (a.addr (a.d.C.src e))) (inside : a.unknown u p (a.addr (a.d.C.dst e))) :
    a.seed u p s (a.addr (a.d.C.dst e)) ≤ a.price s (a.addr (a.d.C.src e)) + a.d.cost e := by
  rw [seed]
  split
  · exact Nat.zero_le _
  rcases a.classified u p _ out with h|h
  · have j := (a.chosen u p _).mp inside
    have y := (a.group_iff u p _ _).mpr (And.intro j rfl)
    exact Nat.le_trans (Nat.min_le_left ..)
      (Nat.le_trans (Minimum.below _ _ y) (a.d.direct_at _ s e h))
  · let x := a.d.C.src e
    let y := a.d.C.dst e
    let t := a.site u x
    have z : a.price s (a.addr x) = a.price s t + a.price t (a.addr x) := h.2 s m
    have q : a.price t (a.addr y) ≤ a.price t (a.addr x) + a.d.cost e := by
      have d := a.d.b.model.E.triangle t (a.addr x) (a.addr y)
      have l := a.d.edge (a.addr x) (a.shown _) e
      have w := a.d.b.model.E.zero (a.addr x)
      change a.price (a.addr x) (a.addr y) ≤ a.price (a.addr x) (a.addr x) + a.d.cost e at l
      change a.price (a.addr x) (a.addr x) = 0 at w
      change a.price t (a.addr y) ≤ a.price t (a.addr x) + a.price (a.addr x) (a.addr y) at d
      omega
    refine Nat.le_trans (Nat.min_le_right ..)
      (Nat.le_trans (Minimum.below _ _ (a.in_sites u x h.1)) ?_)
    change a.price s t + a.price t (a.addr y) ≤ a.price s (a.addr x) + a.d.cost e
    omega

theorem starts (m : s ∈ a.points u) : Starts (a.job u p s) s (a.price s) := by
  refine ⟨fun v k => (a.d.exact a.d.closed (a.plain u s m) (a.visible _ _ _ k)).1,
    fun _ => ?_,?_,a.d.b.model.E.zero _,fun e => a.d.edge _ (a.plain u _ m) e,?_⟩
  · change a.seed u p s s = 0
    simp [seed]
  · rintro v c _ rfl;exact a.lower u p s v m
  · intro e out inside
    exact ⟨_,a.incoming u p s m e out inside,rfl⟩

theorem active_iff : v ∈ a.names u p ↔ a.unknown u p v := by
  simp only [names,targets,List.mem_map,Index.mem,unknown]
  exact ⟨fun ⟨x,h,k⟩ => ⟨x,k,h⟩,fun ⟨x,k,h⟩ => ⟨x,h,k⟩⟩
theorem name_length : (a.names u p).length = a.count u p :=
  (List.length_map a.addr).trans (a.length_targets ..)
theorem seeds : Seeds (a.job u p s) (a.names u p) (fun v => some (a.seed u p s v)) := by
  intro v c
  change _ ↔ a.unknown u p v ∧ a.seed u p s v = c
  rw [a.active_iff,Option.some.injEq]

theorem read (h : a.unknown u p v) :
    Trie.get (a.recovered u p s) (a.d.b.a.v v) = nat (a.price s v) :=
  sparse.entry a.d.b.a.inj ((a.d.b.p.G.vertices.mem _ _).mpr h) _

end Planar.SCPU.Shore
