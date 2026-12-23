module

public import Convolution.Heavy.Input

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Precomputation is over primes and input masks, never over the
cross product of primes with cuts. Each prime gets two tables and
one residue for the radix itself. -/

namespace MSSC.Heavy

open Wide

abbrev Pairing := Table × Table × Int
abbrev Cache := Nat → List Pairing

def red (d : Nat) (f : Table) (p : Nat) :=
  support (cube d) fun a => f a % (p:Int)

def Digit.entry (q : Digit) (p : Nat) : Pairing :=
  (red q.n q.X p,red q.n q.Y p,(2:Int)^q.w % (p:Int))

def Digit.cache (q : Digit) : Cache :=
  group ((keys q.w).map fun p => (p,q.entry p))

theorem Digit.cached {q : Digit} {p : Nat} (hp : p ∈ keys q.w) (t : Pairing) :
    (q.cache p).headD t = q.entry p := by
  apply group_head
  · exact List.mem_map.mpr ⟨p,hp,rfl⟩
  intro v hv
  obtain ⟨a,_,e⟩ := List.mem_map.mp hv
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rfl

theorem bound_digit {w : Nat} {a : Int} (h : 0 ≤ a ∧ a < (2:Int)^w) :
    a.natAbs ≤ 2^w := by
  have e : ((2^w:Nat):Int) = (2:Int)^w := Int.natCast_pow 2 _
  omega

namespace Given
variable {A I : Type} [Model A] {n p : I → Nat} {x : I → A} {q : I → Digit} {f : I → Table}

def reduce (h : Given n x q) (hp : Known n x p) (hf : Fast n x f)
    (bound : ∀ i a, 0 ≤ f i a ∧ f i a < (2:Int)^(q i).w) :
    Work n x (fun i => red (q i).n (f i) (p i)) (space q) := by
  let l i := cube (q i).n
  have a := (hf.member l).get ((ShortRows.cube h.poly).arg _)
  apply Long.fill h.dimension h.pos h.shelf.pay
  exact (Long.read a (fun _ => bound_digit (bound ..)) (.refl _ _)).mod (hp.cast.member l)

def entry (h : Given n x q) (hp : Known n x p) :
    Work n x (fun i => (q i).entry (p i)) (space q) := by
  have u := h.get.snd.snd
  have a := h.reduce hp u.fst fun i => (q i).left
  have b := h.reduce hp u.snd fun i => (q i).right
  have c := ((Long.power h.wid (.refl n _)).mod hp.cast).code
  exact a.both (b.both (c.budget (h.shelf.pay.mono
    (fun _ => Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))))

def prepare (h : Given n x q) : Work n x (fun i => (q i).cache) (base q) := by
  let l := poolOf q
  let f i p := (p,(q i).entry p)
  have hc : Within n (fun i => mass (l i) (fun _ => peakRate (q i).n + 1)) (base q) := by
    simp only [mass_const,Nat.mul_add,Nat.mul_one]
    exact (h.count.product (.refl n (space q)) h.pos (fun _ => peak_positive _)).add h.pool.count
  have g := (h.member l).entry (h.short.arg x)
  have a : Batch n x (fun i => (l i).map (f i)) (base q) :=
    ⟨h.pool.code.collect (w:=fun i _ => space q i) (((Fast.id _).snd.work _).both g) hc,
     by simp only [List.length_map]; exact h.pool.count⟩
  apply a.group
  obtain ⟨e,he⟩ := h.short
  refine ⟨e,fun z => ?_⟩
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp z.2.property
  dsimp only
  rw [← eq]
  exact he ⟨z.1,p,hp⟩

end Given
end MSSC.Heavy
