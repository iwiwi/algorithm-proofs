module

public import Convolution.Code

@[expose] public section
set_option autoImplicit false

namespace MSSC
variable {A B C D I J : Type} [Model A] [Model B] [Model C] [Model D] {n a b c t r : I → Nat} {x : I → A} {xs : I → List B}
         {v : I → C} {y : I → B}

abbrev Tick (r : I → Nat) := (i : I) × Fin (r i)

def Work.iterate (s : I → Nat → B) (hr : Fast n x r) (hp : Poly n r)
    (h0 : Work n x (fun i => s i 0) b)
    (body : Work (fun p : Tick r => n p.1) (fun p => (x p.1,p.2.val,s p.1 p.2.val))
        (fun p => s p.1 (p.2.val+1)) (fun p => b p.1)) :
    Work n x (fun i => s i (r i)) b := by
  have hi := (Work.id (n := n) x).kpair
    ((hr.work b).kpair h0 (.refl _ _) (.refl _ _)) ((Poly.const 1).within b) (.refl _ _)
  apply hi.thenDo
  apply (Work.loop (s := s) (t := fun i _ => b i) body).budget
  have hbits := hp.small.bits_nat
  apply Within.ofFactor (hp.mul (hbits.add (.const 1)))
  intro i
  simp only [Function.comp_apply]
  rw [Nat.mul_assoc]
  have w : mass (List.range (r i)) (fun j => b i + bits j) ≤
      (List.range (r i)).length * ((bits (r i) + 1) * (b i + 1)) := by
    apply mass_bound
    intro j hj
    have := bits_mono (Nat.le_of_lt (List.mem_range.mp hj))
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  simpa only [List.length_range] using w

def Fast.iterate (s : I → Nat → B) (hr : Fast n x r) (hp : Poly n r)
    (h0 : Fast n x (fun i => s i 0))
    (body : Fast (fun p : Tick r => n p.1) (fun p => (x p.1,p.2.val,s p.1 p.2.val))
        (fun p => s p.1 (p.2.val+1))) :
    Fast n x (fun i => s i (r i)) := Work.iterate s hr hp h0 body

def Fast.tick (hv : Fast n x v) (r : I → Nat) (s : I → Nat → B) :
    Fast (fun p : Tick r => n p.1) (fun p => (x p.1,p.2.val,s p.1 p.2.val))
      (fun p => v p.1) := (hv.pull Sigma.fst).attach _

def Known.tick [Sized C] (hv : Known n x v) (r : I → Nat) (s : I → Nat → B) :
    Known (fun p : Tick r => n p.1) (fun p => (x p.1,p.2.val,s p.1 p.2.val))
      (fun p => v p.1) := (hv.pull Sigma.fst).attach _

theorem Poly.tick (hp : Poly n r) :
    Poly (fun p : Tick r => n p.1) (fun p => p.2.val) :=
  (hp.reindex Sigma.fst).mono fun p => Nat.le_of_lt p.2.isLt

def Known.pow (ha : Known n x a) (hr : Fast n x r) (hp : Poly n r) :
    Known n x (fun i => a i ^ r i) := by
  refine ⟨?_,ha.small.pow hp⟩
  let s := fun i j => a i ^ j
  apply Fast.iterate s hr hp
  · simpa [s] using (Known.nat (n := n) x 1).fast
  have hi := ha.tick r s
  have hs : Small (fun p : Tick r => n p.1) (fun p => s p.1 p.2.val) :=
    hi.small.pow hp.tick
  exact ((((Fast.id _).snd.snd.see hs).mul hi).fast).change
    (fun _ => by simp only [s,Nat.pow_succ])

def Known.power2 (hr : Fast n x r) (hp : Poly n r) :
    Known n x (fun i => 2^r i) := (Known.nat _ 2).pow hr hp

def Known.range (hr : Known n x r) :
    Work n x (fun i => List.range (r i)) r := by
  apply hr.fast.before
  apply (Work.range r).budget
  exact Within.ofFactor hr.small.bits_nat (fun _ => by simp [Nat.mul_comm])

def Fast.member (hv : Fast n x v) (xs : I → List B) :
    Fast (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => v p.1) := (hv.pull Sigma.fst).attach _

def Known.member [Sized C] (hv : Known n x v) (xs : I → List B) :
    Known (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => v p.1) := (hv.pull Sigma.fst).attach _

theorem Small.items [Sized B] (h : Small n xs) :
    Small (fun p : AtList xs => n p.1) (fun p => p.2.val) :=
  (h.reindex Sigma.fst).members (fun p => p.2.property)

def Fast.listLength (h : Fast n x xs) (hp : Poly n (fun i => (xs i).length)) :
    Fast n x (fun i => (xs i).length) := h.feed ((Work.length xs).fast (hp.add (.const 1)))

def Known.length [Sized B] (h : Known n x xs) : Known n x (fun i => (xs i).length) :=
  (h.fast.listLength h.small.length).nat h.small.length

def Known.tail [Sized B] (h : Known n x xs) : Known n x (fun i => (xs i).tail) := by
  refine ⟨h.fast.tail, Poly.mono h.small ?_⟩
  intro i
  change mass (xs i).tail _ + 1 ≤ mass (xs i) _ + 1
  cases xs i <;> simp

def Known.head [Sized B] (h : Known n x xs) (hy : Known n x y) :
    Known n x (fun i => (xs i).headD (y i)) := by
  refine ⟨h.fast.head hy.fast, (Poly.add h.small hy.small).mono ?_⟩
  intro i
  change Sized.size ((xs i).headD (y i)) ≤ mass (xs i) _ + 1 + Sized.size (y i)
  cases xs i <;> simp [List.headD] <;> omega

def Known.cons [Sized B] (hy : Known n x y) (h : Known n x xs) :
    Known n x (fun i => y i :: xs i) := by
  refine ⟨hy.fast.cons h.fast, ((Poly.add h.small hy.small).add (.const 1)).mono ?_⟩
  intro i
  change mass (_ :: _) _ + 1 ≤ mass (xs i) _ + 1 + Sized.size _ + 1
  simp only [mass_cons]
  omega

def Known.nil [Sized B] (x : I → A) : Known n x (fun _ => ([] : List B)) :=
  (Fast.nil x B).see (.const _)

def Work.collect {f : I → B → C} {w : I → B → Nat}
    (hxs : Work n x xs b)
    (hf : Work (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val) (fun p => w p.1 p.2.val))
    (hc : Within n (fun i => mass (xs i) (fun v => w i v + 1)) b) :
    Work n x (fun i => (xs i).map (f i)) b :=
  hxs.save ((Work.each (f := f) (t := w) hf).budget hc)

def Work.eachFast {f : I → B → C} (hxs : Work n x xs b)
    (hl : Within n (fun i => (xs i).length) b)
    (hf : Fast (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val)) (fun p => f p.1 p.2.val)) :
    Work n x (fun i => (xs i).map (f i)) b := by
  apply hxs.collect (w := fun _ _ => 1) hf
  simp only [mass_const]
  exact hl.factor (.const _)

def Fast.map {f : I → B → C} (hxs : Fast n x xs)
    (hl : Poly n (fun i => (xs i).length))
    (hf : Fast (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val)) (fun p => f p.1 p.2.val)) :
    Fast n x (fun i => (xs i).map (f i)) :=
  Work.eachFast hxs (hl.within _) hf

def Known.map [Sized B] [Sized C] {f : I → B → C} (hxs : Known n x xs)
    (hf : Known (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val)) (fun p => f p.1 p.2.val)) :
    Known n x (fun i => (xs i).map (f i)) := by
  refine ⟨hxs.fast.map hxs.small.length hf.fast, Small.list ?_ ?_⟩
  · simpa only [List.length_map] using hxs.small.length
  obtain ⟨d,hd⟩ := hf.small
  refine ⟨d, fun ⟨i,a,h⟩ => ?_⟩
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact hd ⟨i,z,hz⟩

def Work.concat {f : I → B → List C} {w : I → B → Nat}
    (hxs : Work n x xs b)
    (hf : Work (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val) (fun p => w p.1 p.2.val))
    (hc : Within n (fun i => mass (xs i) (fun v => w i v + 1)) b)
    (hl : Within n (fun i => (xs i).length + (List.flatMap (f i) (xs i)).length) b) :
    Work n x (fun i => (xs i).flatMap (f i)) b := by
  have h := hxs.collect (f := f) (w := w) hf hc
  apply (h.thenDo ((Work.flatten (fun i => (xs i).map (f i))).budget ?_)).change
  · intro i; simp [List.flatMap_def]
  simp only [mass_map, mass_add, mass_const, Nat.mul_one]
  exact (Within.by_le (fun i => by rw [length_bind, List.length_map, Nat.add_comm]; exact Nat.le_refl _)).trans hl

def Work.concatFast {f : I → B → List C} (hxs : Work n x xs b)
    (hl : Within n (fun i => (xs i).length) b)
    (ho : Within n (fun i => (List.flatMap (f i) (xs i)).length) b)
    (hf : Fast (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val)) (fun p => f p.1 p.2.val)) :
    Work n x (fun i => (xs i).flatMap (f i)) b := by
  apply hxs.concat (w := fun _ _ => 1) hf _ (hl.add ho)
  simp only [mass_const]
  exact hl.factor (.const _)

def Work.filter {f : I → B → Bool} (hxs : Work n x xs b)
    (hl : Within n (fun i => (xs i).length) b)
    (hf : Fast (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val)) (fun p => f p.1 p.2.val)) :
    Work n x (fun i => (xs i).filter (f i)) b := by
  let g := fun i z => if f i z then [z] else []
  have e : ∀ i, (xs i).flatMap (g i) = (xs i).filter (f i) := by
    intro i
    induction xs i with
    | nil => rfl
    | cons a l ih => cases ha : f i a <;> simp [g, ha, ← ih]
  have h : Within n (fun i => ((xs i).flatMap (g i)).length) b := by
    apply Within.trans _ hl
    exact .by_le fun i => by rw [e]; exact List.length_filter_le _ _
  exact (hxs.concatFast hl h (hf.choose ((Fast.id _).snd.cons (Fast.nil _ _)) (Fast.nil _ _))).change e

end MSSC
