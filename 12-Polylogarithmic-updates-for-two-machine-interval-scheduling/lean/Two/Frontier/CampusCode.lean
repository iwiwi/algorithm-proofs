module
public import Two.Frontier.CampusRead
public import Two.Listing.Report

@[expose] public section
namespace Two.Campus
open Machine Cell Clock

/-- Grades 3 and 4 carry two additional powers for signed arithmetic. -/
def factor (n k : Nat) := k * L n ^ 5
def startup (n k : Nat) := k * L n ^ 6

theorem raise {i j p q : Nat} (n : Nat) (h : i≤j) (e : p≤q) :
    i * L n ^ p ≤ j * L n ^ q :=
  Nat.mul_le_mul h (Nat.pow_le_pow_right (pos n) e)

theorem covers (n : Nat) : bits (n+1) = L n := by simp [L]

structure Program (A : Algorithm) (k c : Nat) : Prop where
  openList : ∀ {n : Nat} {s : List Job}, s.length ≤ n → Clean s →
    ∃ b, Opened A n s (start s).bytes b ∧ b≤startup n k*(s.length+1)
  step : ∀ {n : Nat} {z : Campus} {u : Request}, z.m ≤ n → z.Stable → RawLegal z.book.pool u →
    ∃ t, Run (L n) A.update (pair z.bytes (rawEdit u)) (z.result u) t ∧
      delivery n 0 + t ≤ factor n k*z.charge u
  query : ∀ {n : Nat} {z : Campus} {s : List Job}, z.m ≤ n → z.Holds s →
    ∃ d, Counted A n s z.bytes c d ∧ d≤factor n k

variable {I : Type} {D : Context I} {a : I → Cell} {m len n : I → Nat}

theorem withIO {δ : Nat} (c : Work δ D m a) (per : ∀ i, L (n i) = D.size i)
    (p : ∀ i, len i+1 ≤ m i) :
    ∃ k, ∀ i, ∃ t, Run (L (n i)) c.code (D.input i) (a i) t ∧
      delivery (n i) (len i) + t ≤ k * L (n i)^(δ+2) * m i := by
  obtain ⟨k,h⟩ := c.bound
  refine ⟨16+k,fun i => ?_⟩
  obtain ⟨t,u,e⟩ := h i
  refine ⟨t,by rw [per i]; exact u,?_⟩
  rw [delivery,covers,Nat.add_mul 16 k,Nat.add_mul]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul _ (p i)
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (pos _) (by omega)
  · rw [per i]
    exact e

def calls (n : I → Nat) (a : I → Cell) : Context I where
  input := a
  size i := L (n i)
  ample _ := two _

structure Initial where
  n : Nat
  s : List Job
  small : s.length≤n
  clean : Clean s

structure QueryCase where
  n : Nat
  z : Campus
  small : z.m≤n
  ok : z.Stable

structure Call extends QueryCase where
  u : Request
  ready : RawLegal z.book.pool u

/-- Listing uses no numerical ranks. Its context size is constant. -/
def outputs : Context QueryCase where
  input i := i.z.bytes
  size _ := 2
  ample _ := Nat.le_refl _

def enumerate : Work 0 outputs
    (fun i => 12 * listingSize i.z.book.pool.length (Output.selected i.z.book).length)
    (fun i => rawList (Output.selected i.z.book)) :=
  Output.report (D:=outputs) (s:=fun i : QueryCase => i.z.book) (Fast.input outputs).right.left
    (fun i => i.ok.book.good) (fun i => i.ok.book.len)

theorem listing_cost {r a t s : Nat}
    (u : t ≤ r * 2^(0+2) * (12 * listingSize s a)) :
    32*(a+1) + t ≤ (32 + r * 2^(0+2)*12) * listingSize s a := by
  rw [Nat.add_mul,Nat.mul_assoc (r * 2^(0+2))]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (listing_min s a)) u

/-- A computable closed compiler result with uniform coefficients. -/
def compiled : {A : Algorithm // ∃ k c, Program A k c} := by
  let D := calls Initial.n (fun i => rawList i.s)
  have h := (setup Initial.clean ((Poly.size D).mono (fun i => monotone i.small))
    (Fast.input D)).raiseTo 4
  let E := calls QueryCase.n (fun i => i.z.bytes)
  have a := Read.of_bytes QueryCase.ok (Fast.input E)
    ((Poly.size E).mono (fun i => monotone i.small))
  let F := calls (fun i : Call => i.n) (fun i => pair i.z.bytes (rawEdit i.u))
  have b := Read.of_bytes (z:=fun i : Call => i.z) (fun i => i.ok) (Fast.input F).left
    ((Poly.size F).mono (fun i => monotone i.small))
  have w := b.update (Fast.input F).right Call.ready
  refine ⟨⟨h.code,w.code,a.reply.code,enumerate.code⟩,?_⟩
  obtain ⟨i,hi⟩ := withIO h (n:=Initial.n) (len:=fun i => i.s.length)
    (fun _ => rfl) (fun _ => Nat.le_refl _)
  obtain ⟨j,hj⟩ := withIO a.reply (n:=QueryCase.n) (len:=fun _ => 0)
    (fun _ => rfl) (fun _ => Nat.le_refl _)
  obtain ⟨l,hl⟩ := withIO w (n:=fun i => i.n) (len:=fun _ => 0)
    (fun _ => rfl) w.pos
  obtain ⟨r,hr⟩ := enumerate.bound
  let k := i+j+l
  refine ⟨k,32+r*2^(0+2)*12,?_,?_,?_⟩
  · intro n s m c
    obtain ⟨t,r,f⟩ := hi ⟨n,s,m,c⟩
    exact ⟨_,⟨t,r,rfl⟩,Nat.le_trans f
      (Nat.mul_le_mul_right _ (raise n (show i≤k by unfold k; omega) (by decide)))⟩
  · intro n z u m v p
    obtain ⟨t,r,f⟩ := hl ⟨⟨n,z,m,v⟩,u,p⟩
    exact ⟨_,r,Nat.le_trans f
      (Nat.mul_le_mul_right _ (raise n (show l≤k by unfold k; omega) (by decide)))⟩
  · intro n z s m v
    obtain ⟨t,read,f⟩ := hj ⟨n,z,m,v.toStable⟩
    rw [Nat.mul_one] at f
    refine ⟨_,⟨_,t,read,v.reply,rfl,?_⟩,Nat.le_trans f (raise n (show j≤k by unfold k; omega) (by decide))⟩
    obtain ⟨c,e,g⟩ := hr ⟨n,z,m,v.toStable⟩
    obtain ⟨⟨p,b,h⟩,u,q⟩ := Output.selection v.book v.perm
    have same := Output.length_eq q v.reply
    refine ⟨_,p,c,e,b,h,u,same,?_⟩
    rw [←same]
    rw [← v.perm.length_eq]
    exact listing_cost g

end Two.Campus
