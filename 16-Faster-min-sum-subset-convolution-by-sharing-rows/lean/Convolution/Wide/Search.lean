module

public import Convolution.Wide.Trials

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! The complete outer search costs one factor linear in the bit
bound, up to a polynomial in the dimension and the header length. -/

namespace MSSC.Wide.Have

variable {A I : Type} [Model A] {n k L : I → Nat} {x : I → A} {q : I → Query}

def extend {u t v : I → Nat} (h : Known n x L) (hs : Small n u) (a : Act n v x u t) :
    Act n v x (fun i => u i * L i) t :=
  a.saveLocal ((((Fast.id _).snd.see hs).mul (h.attach u)).fast.work _)

def next (h : Have n k x q) (hl : Known n x L) (hp : ∀ i, 0 < L i) :
    Act n (fun i => pace (q i).n) x (fun i => pick (q i) (L i) * L i) (fun i => k i * peakRate (q i).n) := by
  let l i := pool (q i).b
  let u i := pick (q i) (L i)
  have ht := known_top (h.get.snd.fst.see h.bit)
  have hb := top_bill h.bit h.width
  have hupp : Within n (fun i => top (q i).b * top (q i).b) (fun i => peakRate (q i).n) := by
    simp only [← Nat.pow_two]
    exact (hb.squared h.room.pos).trans h.room.fits
  have hd : Batch n x l (fun i => k i * peakRate (q i).n) :=
    (ht.primes (fun _ => top_pos _)).grow (hupp.trans h.room.once)
  have hs : ShortRows n l := (ShortRows.range ht.small).filter (fun _ => primeTest)
  have hu : Small n u := hs.at_mem (y := u) fun i => pick_mem (q i) (L i)
  have hcost := h.room.small.mul (peak_small h.room.dim)
  have a : Known (fun z : AtList l => n z.1) (fun z => (x z.1,z.2.val))
      (fun z => z.2.val * L z.1) := (hs.arg x).mul (hl.member l)
  obtain ⟨hw,sw⟩ := (h.member l).points a
    (fun z => Nat.mul_pos (mem_primes.mp z.2.property).2.pos (hp _))
  have hv := hd.minimizeAct (v := fun i => pace (q i).n) (y := fun _ => 0) (c := fun i => peakRate (q i).n) (f := fun i p => score (q i) (p*L i))
    hs hcost (.nat _ 0) hw sw
    ((hb.mono (fun i => pool_le (q i).b)).product (.refl n (fun i => peakRate (q i).n)) h.room.pos (fun _ => peak_positive _))
  have eq : (fun i => MSSC.select (l i) 0 (fun p => score (q i) (p * L i))) = u :=
    funext fun _ => rfl
  rw [eq] at hv
  exact extend hl hu hv

def limit (h : Have n k x q) :
    Certified (Act n (fun i => pace (q i).n) x (fun i => rounds (q i)) (fun i => peakRate (q i).n))
      (Poly n (fun i => rounds (q i))) := by
  obtain ⟨a,b⟩ := h.points (.nat _ 1) (fun _ => by decide)
  have u := ((Fast.id (n := n) _).see b).bitSize.add (.const _ 1)
  exact ⟨a.finish u.fast,u.poly⟩

def search (h : Have n k x q) :
    Certified (Act n (fun i => pace (q i).n) x (fun i => modulus (q i) (rounds (q i))) (fun i => k i * peakRate (q i).n))
      (Small n (fun i => modulus (q i) (rounds (q i)))) := by
  let r i := rounds (q i)
  let s i := modulus (q i)
  obtain ⟨a,hr⟩ := h.limit
  have ht := (known_top (h.get.snd.fst.see h.bit)).small
  refine ⟨(a.budget h.room.once).save ?_,(ht.pow hr).le fun i => (safe _ _).2⟩
  let X i := (x i,r i)
  apply Act.iterate (r := r) s (Fast.id X).snd hr ((Known.nat _ 1).fast.act _ _)
  have he : Small (fun z : Tick r => n z.1) (fun z => s z.1 z.2.val) :=
    ((ht.reindex Sigma.fst).pow hr.tick).le fun z => (safe _ _).2
  have h' := ((h.attach r).pull (Sigma.fst (β := fun i => Fin (r i)))).attach
    (fun z => (z.2.val,s z.1 z.2.val))
  exact (h'.next ((Fast.id _).snd.snd.see he) (fun _ => (safe _ _).1)).change fun _ => rfl

def answer (h : Have n k x q) :
    Certified (Act n (fun i => pace (q i).n) x (fun i => (q i).result) (fun i => k i * peakRate (q i).n))
      (ShortTable n (fun i => (q i).result)) := by
  obtain ⟨a,b⟩ := h.search
  let v i := modulus (q i) (rounds (q i))
  obtain ⟨c,d⟩ := (h.attach v).trial ((Fast.id _).snd.see b) (fun _ => (safe _ _).1)
  have e : (fun i => counts (q i) (v i)) = (fun i => (q i).result) :=
    funext fun i => correct (h.bound i)
  rw [← e]
  exact ⟨a.save (c.budget h.room.once),d⟩

end MSSC.Wide.Have
