module

public import Convolution.Reserve.Compile
public import Convolution.Stream.Join

@[expose] public section
set_option autoImplicit false

namespace MSSC.Reserve

def approx (x : Input) (j : Nat) :=
  if x.n ≤ 16 then x.solve else value x j

def output (x : Input) (j : Nat) := encode x.n (approx x j)

def Run.programCost : Act Run.size Run.speed Run.raw (fun u => output u.input u.number) Run.budget := by
  apply (Run.read.act _).thenDo
  apply (Run.given.N.known.le (.nat _ 16)).branchAct
  · let v := fun z : {u : Run // decide (u.input.n ≤ 16)=true} => z.val.input
    have h := (Fast.id (n := fun z => (v z).size) (fun z => z.val.data)).snd.before
      (Input.direct.pull v)
    apply ((h.act _).change ?_).budget
    · apply Poly.within
      apply (Poly.const (3^16)).mono
      exact fun z => Nat.pow_le_pow_right (by decide) (of_decide_eq_true z.property)
    · intro z
      simp only [v,output,approx,ite_eq_left (of_decide_eq_true z.property)]
  · exact (Run.write.pull Subtype.val).change fun z => by
      simp only [output,approx,ite_eq_right (of_decide_eq_false z.property)]

def program := Run.programCost.schedule

def F (x : Input) := encode x.n x.f
def G (x : Input) := encode x.n x.g

theorem run :
    ∃ e, ∀ x : Input, ∀ j < passes x.n,
      Allowance (gear x.n) program (passInput x.n x.b j (F x) (G x)) (array (output x j))
        ((x.n+x.b+2)^e*(2^x.n+1)) := by
  obtain ⟨e,he⟩ := Run.programCost.realized
  refine ⟨e,?_⟩
  intro x j hj
  let z : Run := ⟨x,j,hj⟩
  have hs : fits z.raw (passInput x.n x.b j (F x) (G x)) := fits_pair (fits_nat.mpr rfl) x.stored
  obtain ⟨v,hv,ht⟩ := he z _ hs
  rw [ints_exact hv] at ht
  exact ht

theorem fitsF (x : Input) : BlockFits x.n x.b (F x) := by
  refine ⟨by simp [F,encode],?_⟩
  intro v hv
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hv
  exact x.smallF s

theorem fitsG (x : Input) : BlockFits x.n x.b (G x) := by
  refine ⟨by simp [G,encode],?_⟩
  intro v hv
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hv
  exact x.smallG s

theorem fitsOut (x : Input) (j : Nat) : BlockFits x.n (x.b+1) (output x j) := by
  rw [output,approx]
  split
  · exact x.correct.lists.fits (fitsF x) (fitsG x)
  refine ⟨by simp [encode],?_⟩
  intro v hv
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
  exact small (mem_cube.mp hs) j

open Halves

theorem below (x : Input) {s : Mask} (hs : s.length=x.n) (j : Nat) :
    x.solve s ≤ atMask (output x j) s := by
  rw [atMask,output,get_encode _ hs,approx]
  split
  · exact Int.le_refl _
  · exact lower hs _

theorem reaches (x : Input) {s : Mask} (hs : s.length=x.n) :
    ∃ j < passes x.n, atMask (output x j) s = x.solve s := by
  obtain ⟨j,hj,h⟩ := equal hs
  refine ⟨j,hj,?_⟩
  rw [atMask,output,get_encode _ hs,approx]
  split
  · rfl
  · exact h

end MSSC.Reserve
