module

public import Diameter.Bands.Period

@[expose] public section

/-!
# Composing the interval maps

The same list works for every pair. A comparison of two sums with
three terms at a time suffices both to transport shortest walks and
to recover extremizers.
-/

namespace Diameter.Bands

open Meter

def encode : Scales → Int → Meter Int
  | [], x => ⟨x,1⟩
  | (p,r,b)::ss, x => (encode ss (narrow p r b x)).add 9

def decode : Scales → Int → Meter Int
  | [], y => ⟨y,1⟩
  | (p,r,b)::ss, y =>
    let z := decode ss y
    ⟨widen p r b z.out,z.work+8⟩

variable {ss : Scales} {x y z u v w : Int}

theorem encode_work (ss : Scales) (x : Int) :
    (encode ss x).work = 9*ss.length+1 := by
  induction ss generalizing x with
  | nil => rfl
  | cons t ss ih => simp [encode,ih,Nat.mul_succ]; omega

theorem decode_work (ss : Scales) (x : Int) :
    (decode ss x).work = 8*ss.length+1 := by
  induction ss with
  | nil => rfl
  | cons t ss ih => simp [decode,ih,Nat.mul_succ]

theorem mono (h : Valid ss) (t : x ≤ y) :
    (encode ss x).out ≤ (encode ss y).out := by
  induction ss generalizing x y with
  | nil => exact t
  | cons a ss ih =>
    obtain ⟨u,v,w⟩ := h a List.mem_cons_self
    exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) (gap u v w t).1

theorem bounded (h : Valid ss) (x : Int) : (encode ss x).out.natAbs ≤ x.natAbs := by
  induction ss generalizing x with
  | nil => exact Nat.le_refl _
  | cons a ss ih =>
    obtain ⟨u,v,w⟩ := h a List.mem_cons_self
    exact Nat.le_trans (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) _) (contract u v w x)

theorem encDec (h : Valid ss) (p : Aligned ss x u) :
    (encode ss x).out = u ∧ (decode ss u).out = x := by
  induction ss generalizing x with
  | nil => exact ⟨p,Eq.symm p⟩
  | cons a ss ih =>
    obtain ⟨p,r,b⟩ := a
    obtain ⟨j,t,c⟩ := h _ List.mem_cons_self
    obtain ⟨k,e,l,v,rfl,m⟩ := p
    obtain ⟨o,q⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) m
    obtain ⟨g,f⟩ := on_band j t c l v k
    simp only [encode,decode,add_out,g,o,q,f,and_self]

theorem aligned0 (h : Valid ss) : Aligned ss 0 0 := by
  induction ss with
  | nil => rfl
  | cons a ss ih =>
    obtain ⟨j,_,_⟩ := h a List.mem_cons_self
    refine ⟨0,0,Int.neg_nonpos_of_nonneg j,j,by simp,?_⟩
    simpa only [Int.mul_zero,Int.add_zero] using ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem triangle (h : Valid ss) (a : Aligned ss x u) (d : Aligned ss y v)
    (c : Aligned ss z w) :
    (x ≤ y+z ↔ u ≤ v+w) ∧ (x = y+z ↔ u = v+w) := by
  induction ss generalizing x y z with
  | nil =>
    simp only [Aligned] at a d c
    simp [a,d,c]
  | cons t ss ih =>
    obtain ⟨p,r,b⟩ := t
    obtain ⟨j,f,g⟩ := h _ List.mem_cons_self
    obtain ⟨k,e,l,m,rfl,i⟩ := a
    obtain ⟨k',e',l',m',rfl,i'⟩ := d
    obtain ⟨k'',e'',l'',m'',rfl,i''⟩ := c
    dsimp only at j f g
    have s := sign j f g (e:=e-e'-e'') (by omega) (by omega) (k-k'-k'')
    simp only [Int.mul_sub] at s
    have t := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) i i' i''
    omega

theorem order (h : Valid ss) (a : Aligned ss x u) (b : Aligned ss y v) :
    x ≤ y ↔ u ≤ v := by simpa using (triangle h a b (aligned0 h)).1

end Diameter.Bands
