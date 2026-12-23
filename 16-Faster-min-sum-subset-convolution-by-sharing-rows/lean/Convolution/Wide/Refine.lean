module

public import Convolution.Wide.Queries

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

namespace MSSC.Wide

variable {A I : Type} [Model A] {n k : I → Nat} {x : I → A} {p : I → Input}

def Value.select {u v w : I → Int} (h : Value n k x u) (hp : ∀ j, 0 < k j)
    (a : Known n x v) (b : Known n x w) :
    Value n k x (fun i => selectValue (u i) (v i) (w i)) := by
  have base := (Value.lit _ 2).mul h hp
  have two := base.add (.lit _ 2) hp
  have one := base.add (.lit _ 1) hp
  have f := (a.eq (.int _ 0)).cond ((b.eq (.int _ 0)).cond two.code one.code) base.code
  refine ⟨f.change (fun _ => by simp [selectValue]),?_⟩
  apply ((two.size.add one.size).add base.size).mono
  intro i
  unfold selectValue
  split
  · split <;> omega
  · omega

def roundsAct {B : Type} [Model B] {r t v : I → Nat} (s : I → Nat → B) (hr : Act n v x r t) (hs : Small n r)
    (h0 : Act n v x (fun i => s i 0) t)
    (body : Act (fun p : Tick r => n p.1) (fun p => v p.1) (fun p => (x p.1,p.2.val,s p.1 p.2.val))
      (fun p => s p.1 (p.2.val+1)) (fun p => k p.1))
    (count : Within n r t) (bill : Within n (fun i => r i * k i) t) :
    Act n v x (fun i => s i (r i)) t := by
  apply (((Fast.id x).act v (fun _ => 1)).kpair (hr.both h0) ((Poly.const 1).within _) (.refl _ _)).thenDo
  apply (Act.loop (s := s) (t := fun i _ => k i) body).budget
  apply (bill.add (count.factor hs.bits_nat)).mono
  intro i
  apply Nat.le_trans (mass_bound (b := k i + bits (r i)) ?_)
  · simp [Nat.mul_add]
  · exact fun j h => Nat.add_le_add_left (bits_mono (Nat.le_of_lt (List.mem_range.mp h))) _

namespace Source

def step {i : I → Nat} (h : Source n x p) (hi : Known n x i)
    (he : ∀ j, i j < (p j).b+1) (hh : Fast n x (fun j => (p j).state (i j))) :
    Act n (fun j => pace (p j).n) x (fun j => (p j).state (i j+1)) (fun j => ((p j).b+1) * peakRate (p j).n) := by
  obtain ⟨a,sa⟩ := h.query hi he hh 0 (Or.inl rfl)
  obtain ⟨b,sb⟩ := h.query hi he hh 1 (Or.inr rfl)
  let v j := (((p j).query (i j) ((p j).state (i j)) 0).result,
    ((p j).query (i j) ((p j).state (i j)) 1).result)
  let l j := cube (p j).n
  let X j := (x j,v j)
  have sk := (ShortRows.cube h.room.dim).arg X
  have hv := (Fast.id (n := n) X).snd.member l
  have g : Source n X p := ⟨h.room,h.get.attach v⟩
  have u := g.stateValue (fun j => Nat.le_of_lt (he j)) (hh.attach v)
  have h₁ := hv.fst.read (sa.pull Sigma.fst) sk
  have h₂ := hv.snd.read (sb.pull Sigma.fst) sk
  apply (a.both b).saveLocal
  simp only [Input.state,Input.step]
  exact fill g.dim h.room.pos (h.room.pay.trans h.room.once)
    (u.select (fun _ => Nat.succ_pos _) h₁ h₂)

def states (h : Source n x p) :
    Act n (fun j => pace (p j).n) x (fun j => (p j).state ((p j).b+1)) (fun j => allowance (p j)) := by
  let r j := (p j).b+1
  let s j := (p j).state
  have hr := h.width.add (.nat _ 1)
  have ht : Within n r (fun j => allowance (p j)) :=
    (Within.by_le (b := fun j => r j * peakRate (p j).n)
      (fun _ => Nat.le_mul_of_pos_right _ (peak_positive _))).trans h.room.full
  apply roundsAct (r := r) (k := fun j => r j * peakRate (p j).n) s (hr.fast.act _ _)
    hr.small ((Fast.zeroTable _).act _ _) _ ht h.room.total
  let X (z : Tick r) := (x z.1,z.2.val,s z.1 z.2.val)
  have gt : Source (fun z : Tick r => n z.1) X (fun z => p z.1) :=
    ⟨h.room.pull Sigma.fst,h.get.tick r s⟩
  have hs : Small (fun z : Tick r => n z.1) (fun z => z.2.val) :=
    (hr.small.reindex Sigma.fst).le fun z => Nat.le_of_lt z.2.isLt
  have hx := Fast.id (n := fun z : Tick r => n z.1) X
  exact gt.step (hx.snd.fst.see hs) (fun z => z.2.isLt) hx.snd.snd

def solve (h : Source n x p) :
    Act n (fun j => pace (p j).n) x (fun j => encode (p j).n (p j).solve) (fun j => allowance (p j)) := by
  let s j := (p j).state ((p j).b+1)
  let X j := (x j,s j)
  let l j := cube (p j).n
  have g : Source n X p := ⟨h.room,h.get.attach s⟩
  have u := g.stateValue (i := fun j => (p j).b+1) (fun _ => Nat.le_refl _) (Fast.id _).snd
  have hw : Within n (fun j => (p j).b) (fun j => (p j).b+1) := .by_le fun _ => Nat.le_succ _
  have a := (Value.lit _ 2).mul (Value.power g.width g.room.pos hw) g.room.pos
  have v := u.sub (a.member l) (fun _ => Nat.succ_pos _)
  have bill : Within n (fun j => 2^(p j).n * ((p j).b+1)^2) (fun j => allowance (p j)) :=
    h.room.pay.trans (h.room.once.trans h.room.full)
  have z : Work n X (fun j => (p j).solve) (fun j => allowance (p j)) :=
    fill g.dim g.room.pos bill v
  apply h.states.saveLocal
  apply z.save
  exact ((g.dim.attach _).write (Fast.id _).snd).budget (full_loop g.room.pos bill)

end Source
end MSSC.Wide
