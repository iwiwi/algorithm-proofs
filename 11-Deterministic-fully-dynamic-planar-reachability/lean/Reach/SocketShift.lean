module
public import Reach.BayClampRun

@[expose] public section

/-! Transport a child mesh by modifying incidence keys. The transformed mesh has exactly twice the original incidence count. -/
namespace Reach.Sockets
open Alg Contours Signs Sweeps
variable {n i j k x y z : Nat} {a b d : Bool} {L M : List Mesh} {W U : Mesh}
  {l r : List Arc} {p q s t : Sheet Nat} {T : PredV Nat} {E H : Net Nat}
  {f g : Nat → Bool} {c : Frame Nat}

def tint (f : Nat → Bool) (a : Bool) (p : Nat × Nat) :=
  (p.1,pair p.2 ((f p.1) ^^ a).toNat)

def change (f : Nat → Bool) (a b : Bool) (A : Hub.Wiring) : Hub.Wiring :=
  (A.1.map (tint f a),A.2.map (tint f b))

def carry (f : Nat → Bool) (d : Bool) (W : Mesh) (b : Bool) :=
  Hub.plus (change f false b W.1) (change f d b W.2)

def shift (f : Nat → Bool) (d : Bool) (W : Mesh) : Mesh :=
  (carry f d W false,carry f d W true)

def eraseIf (d : Bool) (E : Net Nat) := if d then E else Words.separate (plain E)

theorem change_link {A : Hub.Wiring} :
    Hub.link (change f a b A) x y ↔ Hub.link A x y ∧ (f x ^^ a) = (f y ^^ b) := by
  constructor
  · rintro ⟨j,l,r⟩
    obtain ⟨⟨u,i⟩,m,e⟩ := List.mem_map.mp l
    obtain ⟨⟨v,k⟩,n,h⟩ := List.mem_map.mp r
    obtain ⟨rfl,t⟩ := Prod.mk.inj e
    obtain ⟨rfl,z⟩ := Prod.mk.inj h
    obtain ⟨rfl,w⟩ := pair_inj (t.trans z.symm)
    refine ⟨⟨i,m,n⟩,?_⟩
    change (f u ^^ a).toNat = (f v ^^ b).toNat at w
    cases h : f u ^^ a <;> cases g : f v ^^ b <;> simp_all
  rintro ⟨⟨i,l,r⟩,w⟩
  exact ⟨_,List.mem_map_of_mem l,List.mem_map.mpr ⟨_,r,by simp [tint,w]⟩⟩

theorem carry_link :
    Hub.link (carry f d W b) x y ↔
      ∃ v, Hub.link (channel W v) x y ∧
        (f x ^^ (if d then v else false)) = (f y ^^ b) := by
  rw [carry,Hub.link_plus,change_link,change_link]
  cases d <;> simp [Bool.exists_bool,channel,or_and_right]

theorem carry_channel (f d W b) : channel (shift f d W) b = carry f d W b := by cases b <;> rfl

theorem net_plain : plain (net W) x y ↔ ∃ b, Hub.link (channel W b) x y := by
  exact ⟨fun ⟨a,b,t⟩ => ⟨a ^^ b,t⟩,fun ⟨b,t⟩ => ⟨false,b,by simpa [net] using t⟩⟩

theorem bit_test (v a b x y : Bool) :
    (x ^^ v) = (y ^^ (a ^^ b)) ↔ v = ((a ^^ x) ^^ (b ^^ y)) := by
  cases v <;> cases a <;> cases b <;> cases x <;> cases y <;> decide

theorem shift_net (f d W) : net (shift f d W) = gauge f (eraseIf d (net W)) := by
  funext p q
  apply propext
  rw [net,carry_channel,carry_link,gauge,eraseIf]
  cases d
  · simp only [bit_test,Words.separate,net_plain,swapAt,ite_false,reduceCtorEq,exists_and_right]
    cases p.2 <;> cases q.2 <;> cases f p.1 <;> cases f q.1 <;> simp
  simp [bit_test,net,swapAt]

theorem shift_length (f d W) : Sweeps.length (shift f d W) = 2*Sweeps.length W := by
  simp only [Sweeps.length,shift,carry,Hub.sum,Nat.two_mul]
  simp [change,Hub.volume]

end Reach.Sockets
