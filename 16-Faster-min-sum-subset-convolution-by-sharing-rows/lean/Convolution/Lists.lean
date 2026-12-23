module

public import Convolution.Extras

@[expose] public section
set_option autoImplicit false

/-! List products, enumeration and polynomial-length vector operations. -/

namespace MSSC
variable {A B C D I J : Type} [Model A] [Model B] [Model C] [Model D] {n a b c d : I → Nat} {x : I → A} {xs ys : I → List B}
    {zs : I → List C} {y : I → B}

omit [Model B] [Model C] in
theorem nodup_image {l : List B} {f : B → C} (h : l.Nodup)
    (hf : ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v) : (l.map f).Nodup :=
  List.pairwise_map.mpr (h.imp_of_mem fun hu hv hn he => hn (hf _ hu _ hv he))

omit [Model B] [Model C] in
theorem nodup_flat {l : List B} {f : B → List C} (h : l.Nodup)
    (hs : ∀ u ∈ l, (f u).Nodup)
    (hf : ∀ u ∈ l, ∀ v ∈ l, ∀ z ∈ f u, z ∈ f v → u = v) : (l.flatMap f).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨hs, h.imp_of_mem ?_⟩
  intro u v hu hv ne z hz w hw e
  subst w
  exact ne (hf u hu v hv z hz hw)

omit [Model A] [Model B] in
theorem nodup_cross {l : List A} {r : List B} (h : l.Nodup) (hr : r.Nodup) :
    (cross l r).Nodup := by
  apply nodup_flat h
  · intro _ _; exact nodup_image hr (by simp)
  · simp; grind

omit [Model A] in
theorem nodup_draws {l : List A} (h : l.Nodup) (d : Nat) : (draws l d).Nodup := by
  induction d with
  | zero => simp [draws]
  | succ d ih =>
    rw [draws]
    apply nodup_flat h
    · intro _ _; exact nodup_image ih (by simp)
    · simp; grind

def Fast.append (hx : Fast n x xs) (hy : Fast n x ys)
    (px : Poly n (fun i => (xs i).length)) (py : Poly n (fun i => (ys i).length)) :
    Fast n x (fun i => xs i ++ ys i) := by
  have hh := hx.cons (hy.cons (.nil _ _))
  apply (hh.feed ((Work.flatten _).fast ?_)).change
  · intro i; simp
  simpa only [mass_cons,mass_nil,Nat.add_zero] using
    (px.add (.const 1)).add (py.add (.const 1))

def Known.append [Sized B] (hx : Known n x xs) (hy : Known n x ys) :
    Known n x (fun i => xs i ++ ys i) := by
  refine (hx.fast.append hy.fast hx.small.length hy.small.length).see
    ((Poly.add hx.small hy.small).mono ?_)
  intro i
  change mass (xs i ++ ys i) _ + 1 ≤ (mass (xs i) _ + 1) + (mass (ys i) _ + 1)
  rw [mass_append]
  omega

def Batch.append (hx : Batch n x xs b) (hy : Batch n x ys b) :
    Batch n x (fun i => xs i ++ ys i) b := by
  have hh := (hx.code.both hy.code).finish
    ((Fast.id _).fst.cons ((Fast.id _).snd.cons (.nil _ _)))
  refine ⟨?_,by simpa only [List.length_append] using hx.count.add hy.count⟩
  apply (hh.thenDo ((Work.flatten _).budget ?_)).change
  · intro i; simp
  simpa only [Within,mass_cons,mass_nil,Nat.add_zero] using
    (hx.count.add ((Poly.const 1).within b)).add (hy.count.add ((Poly.const 1).within b))

def Batch.change (h : Batch n x xs b) (e : ∀ i, xs i = ys i) : Batch n x ys b :=
  funext e ▸ h

def Batch.attach (h : Batch n x xs b) (v : I → C) :
    Batch n (fun i => (x i,v i)) xs b := ⟨(Fast.id _).fst.before h.code,h.count⟩

def Batch.member (h : Batch n x xs b) (l : I → List C) :
    Batch (fun p : AtList l => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => xs p.1) (fun p => b p.1) := (h.pull Sigma.fst).attach _

def Batch.cross (hx : Batch n x xs b) (hz : Batch n x zs b)
    (hc : Within n (fun i => (xs i).length * (zs i).length) b) :
    Batch n x (fun i => MSSC.cross (xs i) (zs i)) b := by
  apply Batch.bind (hx.code.both hz.code)
  refine ⟨?_, by simpa only [length_cross] using hc⟩
  have h := Fast.id (n := n) (fun i => (xs i,zs i))
  apply (h.fst.work _).concat (f := fun i u => (zs i).map fun z => (u,z))
    (w := fun i _ => (zs i).length)
  · have q := h.snd.member xs
    exact (Batch.fast q |>.map ((Fast.id _).fst.snd.pair (Fast.id _).snd)).code
  · simpa only [mass_add,mass_const,Nat.mul_one] using hc.add hx.count
  · simpa only [length_bind,List.length_map,mass_const] using hx.count.add hc

theorem ShortRows.cross [Sized B] [Sized C] (hx : ShortRows n xs) (hz : ShortRows n zs) :
    ShortRows n (fun i => MSSC.cross (xs i) (zs i)) := by
  let l i := MSSC.cross (xs i) (zs i)
  have hm (p : AtList l) : p.2.val.1 ∈ xs p.1 ∧ p.2.val.2 ∈ zs p.1 :=
    mem_cross.mp p.2.property
  exact Small.pair (Small.reindex hx (fun p : AtList l => ⟨p.1,p.2.val.1,(hm p).1⟩))
    (Small.reindex hz (fun p : AtList l => ⟨p.1,p.2.val.2,(hm p).2⟩))

def Batch.draws (hx : Fast n x xs) (hd : Fast n x d) (pd : Poly n d)
    (pos : ∀ i, 0 < (xs i).length) :
    Batch n x (fun i => MSSC.draws (xs i) (d i)) (fun i => (xs i).length ^ d i) := by
  let t i := (xs i).length ^ d i
  let s i j := MSSC.draws (xs i) j
  refine ⟨?_,Within.by_le fun _ => by simp⟩
  apply Work.iterate s hd pd
  · exact ((Fast.nil _ _).cons (Fast.nil _ _)).work _
  let source := fun p : Tick d => (x p.1,p.2.val,s p.1 p.2.val)
  have hv : Fast (fun p : Tick d => n p.1) source (fun p => s p.1 p.2.val) :=
    (Fast.id _).snd.snd
  have q (p : Tick d) : (xs p.1).length ^ (p.2.val+1) ≤ t p.1 :=
    Nat.pow_le_pow_right (pos _) p.2.isLt
  have u := (Batch.fast (hx.tick d s)).grow (b := fun p => t p.1) (Within.by_le fun p => by
    apply Nat.le_trans _ (q p)
    rw [Nat.pow_succ]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (pos _)))
  have v := (Batch.fast hv).grow (b := fun p => t p.1) (Within.by_le fun p => by
    simp only [s,length_draws]
    exact Nat.pow_le_pow_right (pos _) (Nat.le_of_lt p.2.isLt))
  have w := u.cross v (Within.by_le fun p => by
    simp only [s,length_draws]
    rw [Nat.mul_comm, ← Nat.pow_succ]
    exact q p)
  apply ((w.map (f := fun _ z => z.1 :: z.2)
    ((Fast.id _).snd.fst.cons (Fast.id _).snd.snd)).code).change
  intro p
  simp [s,MSSC.cross,List.map_flatMap,Function.comp_def,MSSC.draws]

theorem ShortRows.draws [Sized B] (hx : ShortRows n xs) (pd : Poly n d) :
    ShortRows n (fun i => MSSC.draws (xs i) (d i)) := by
  let l i := MSSC.draws (xs i) (d i)
  have hl (p : AtList l) := mem_draws.mp p.2.property
  apply Small.list ((pd.reindex Sigma.fst).mono (fun p => Nat.le_of_eq (hl p).1))
  exact Small.reindex hx fun p : AtList (fun q : AtList l => q.2.val) => ⟨p.1.1,p.2.val,(hl p.1).2 _ p.2.property⟩

def Known.drop [Sized B] (h : Known n x xs) (ha : Fast n x a) (hp : Poly n a) :
    Known n x (fun i => (xs i).drop (a i)) := by
  have hh : Fast n x (fun i => (xs i).drop (a i)) := by
    apply Fast.iterate (fun i j => (xs i).drop j) ha hp
    · simpa using h.fast
    exact (Fast.id _).snd.snd.tail.change fun p => by simp
  apply hh.see
  apply Small.list (h.small.length.mono fun _ => by simp)
  exact Small.reindex h.small.items fun p : AtList (fun i => (xs i).drop (a i)) => ⟨p.1,p.2.val,List.mem_of_mem_drop p.2.property⟩

def Known.nth [Sized B] (h : Known n x xs) (ha : Fast n x a) (hp : Poly n a)
    (hy : Known n x y) : Known n x (fun i => (xs i).getD (a i) (y i)) :=
  ((h.drop ha hp).head hy).change fun _ => by
    simp [List.headD_eq_head?_getD,List.getD_eq_getElem?_getD]

def Known.rangeList (ha : Fast n x a) (hp : Poly n a) :
    Known n x (fun i => List.range (a i)) :=
  ((ha.nat hp).range.fast hp).see (Small.list (by simpa using hp) (ShortRows.range hp.small))

theorem Poly.indices (hp : Poly n a) :
    Poly (fun p : AtList (fun i => List.range (a i)) => n p.1) (fun p => p.2.val) :=
  (hp.reindex Sigma.fst).mono (fun p => Nat.le_of_lt (List.mem_range.mp p.2.property))

def Known.min (ha : Known n x a) (hb : Known n x b) :
    Known n x (fun i => Nat.min (a i) (b i)) :=
  (Known.choose (ha.le hb) ha hb).change fun _ => by simp [Nat.min_def]

def Known.take [Sized B] (h : Known n x xs) (ha : Known n x a) (hy : Known n x y) :
    Known n x (fun i => (xs i).take (a i)) := by
  have hu := ha.min h.length
  have pu : Poly n (fun i => Nat.min (a i) (xs i).length) :=
    h.small.length.mono (fun _ => Nat.min_le_right _ _)
  apply ((Known.rangeList hu.fast pu).map (f := fun i j => (xs i).getD j (y i))
    ((h.member _).nth (Fast.id _).snd pu.indices (hy.member _))).change
  intro i
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  have hj : j < (xs i).length := by simp at h₂; omega
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]

def Known.zip [Sized B] [Sized C] (h : Known n x xs) (g : Known n x zs)
    (hy : Known n x y) {z : I → C} (hz : Known n x z) :
    Known n x (fun i => (xs i).zip (zs i)) := by
  have hu := h.length.min g.length
  have pu : Poly n (fun i => Nat.min (xs i).length (zs i).length) :=
    h.small.length.mono (fun _ => Nat.min_le_left _ _)
  apply ((Known.rangeList hu.fast pu).map
    (f := fun i j => ((xs i).getD j (y i),(zs i).getD j (z i)))
    (((h.member _).nth (Fast.id _).snd pu.indices (hy.member _)).pair
      ((g.member _).nth (Fast.id _).snd pu.indices (hz.member _)))).change
  intro i
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  have hj : j < (xs i).length ∧ j < (zs i).length := by simp at h₂; omega
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj.1,List.getElem?_eq_getElem hj.2]

end MSSC
