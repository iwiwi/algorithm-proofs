module
public import Reach.PromoPattern

@[expose] public section

/-! An actual multi-source search chooses the pivot of each reachable port. Its subsequence can be encoded by the interval decoder. -/
namespace Reach.Promote
open Alg Gap Contours Sweeps
variable {i j k n m x y p a b d : Nat} {L B : List Nat} {E F : Wave.Arcs}
  {pos : Nat → Nat} {G : Rel Nat} {T : PredV Nat} {c : Frame Nat}
  {u : Bool} {P Q : Nat → Bool}

def seeds (B : List Nat) : Wave.Seeds Nat := B.map fun x => (x,x)
def first (E : Wave.Arcs) (B : List Nat) := Wave.search E (seeds B)
def owns (D : Tree Nat) (p y : Nat) :=
  (D.get y).isSome && decide ((D.get y).getD 0 = p)
def group (E : Wave.Arcs) (B : List Nat) (pos : Nat → Nat) (n p : Nat) :=
  (List.range n).filter fun i => owns (first E B) p (pos i)
def hit (E : Wave.Arcs) (pos : Nat → Nat) (x i : Nat) := Wave.reach E x (pos i)

theorem owns_spec {D : Tree Nat} :
    owns D p y = true ↔ D.get y = some p := by
  cases e : D.get y <;> simp [owns,e]

theorem selected (m : (first E B).get y = some p) : p ∈ B ∧ Path (Wave.arc E) p y := by
  obtain ⟨s,h,q⟩ := Wave.search_sound m
  obtain ⟨x,l,e⟩ := List.mem_map.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨l,q⟩

theorem reached (m : x ∈ B) (t : Path (Wave.arc E) x y) :
    ∃ p, (first E B).get y = some p :=
  Option.isSome_iff_exists.mp (Wave.search_reached (s:=x) (x:=x) (r:=seeds B)
    (List.mem_map.mpr ⟨x,m,rfl⟩) t)

theorem group_mem : i ∈ group E B pos n p ↔ i < n ∧ (first E B).get (pos i) = some p := by
  rw [group,List.mem_filter,List.mem_range,owns_spec]

theorem group_order (E B pos n p) : (group E B pos n p).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

def Faithful (G : Rel Nat) (E : Wave.Arcs) (B : List Nat) (pos : Nat → Nat) (n : Nat) :=
  ∀ x ∈ B, ∀ i < n, Path (Wave.arc E) x (pos i) ↔ Path G x (pos i)

theorem fan (g : Facial G pos n) (e : Faithful G E B pos n)
    (s : x ∈ B) {a b c d : Nat} (q : Alt a b c d)
    (u : a ∈ group E B pos n p) (v : b ∈ group E B pos n p)
    (w : c ∈ group E B pos n p) (t : d ∈ group E B pos n p)
    (l : hit E pos x a = true) (m : hit E pos x b = false)
    (r : hit E pos x c = true) (z : hit E pos x d = false) : False := by
  have h {i} (a : i ∈ group E B pos n p) :
      signature G pos n x i ↔ hit E pos x i = true := by
    have k := (group_mem.mp a).1
    rw [signature,hit,Wave.reach_spec,e _ s _ k,and_iff_right k]
  have j {i} (a : i ∈ group E B pos n p) : signature G pos n p i := by
    obtain ⟨k,b⟩ := group_mem.mp a
    obtain ⟨d,f⟩ := selected b
    exact ⟨k,(e _ d i k).mp f⟩
  exact one_gap g x p a b c d q ((h u).mpr l) (j v)
    (fun y => Bool.noConfusion (m.symm.trans ((h v).mp y))) ((h w).mpr r) (j t)
    (fun y => Bool.noConfusion (z.symm.trans ((h t).mp y)))

end Reach.Promote
