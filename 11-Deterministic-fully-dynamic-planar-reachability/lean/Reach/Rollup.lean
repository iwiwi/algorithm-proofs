module
public import Reach.Resume
public import Reach.Faces

@[expose] public section

/-! Base, one-circle and two-circle steps with the same input and
output invariant. The hypothesis about a retained drawing is derived
by restriction from a global sphere. -/
namespace Reach.Ribbons
open Flux Words Signs Contours
variable {V J E : Type} [DecidableEq E] {p : Ends Nat E}
    {c : Frame Nat} {T U : PredV Nat} {R : Rel Nat} {base : Nat}
    {L : List E} {XW : List (List E)} {K : Bool → List (List E)}

theorem start_disk (disk : Disk c T p L XW) (real : InGraph R p L)
    (free : ∀ x, T x → x < base) (K : Bool → List (List E)) (hidden : List (List E)) :
    ∃ out, Holds p ⟨L,R,T,base,total c,false,hidden,K⟩ out := by
  have e : InGraph (plain (separate R)) p L := by rw [plain_disks]; exact real
  obtain ⟨out,h,k,w⟩ := compact (disk_geometry disk e)
    (Cert.identical (two_disks _) _) free
  rw [plain_disks] at w
  exact ⟨out,disk_record h k real w rfl⟩

variable {I H X F B : Type} [DecidableEq X]
    {g : Trace I H X F B} {r : Route g} {u : Splice r E} {a : Partition u L}
    {A : I → PredV Nat} {M : B → Rel Nat} {child : I → Record E}
    {table : I → List Arc}

def separateSpaces (child : I → Record E) := ∀ i j, i ≠ j →
  (child i).base + 12*(child i).size ≤ (child j).base ∨
  (child j).base + 12*(child j).size ≤ (child i).base

omit [DecidableEq E] [DecidableEq X] in
theorem private_areas (reserved : separateSpaces child)
    (term : ∀ i x, (child i).T x → U x) :
    apart (fun i => cells (child i)) U := by
  intro i j x a b
  by_cases h : i = j
  · exact .inl h
  right
  rcases a with e|⟨l,r⟩
  · exact term i x e
  rcases b with e|⟨m,s⟩
  · exact term j x e
  rcases reserved i j h with le|le <;> omega

structure Stage (p : Ends Nat E) (a : Partition u L)
    (A : I → PredV Nat) (M : B → Rel Nat) (child : I → Record E)
    (U T : PredV Nat) (base : Nat) : Prop where
  fits : ∀ i, Insertable a i (child i) U (A i)
  reserved : separateSpaces child
  terms : ∀ i x, (child i).T x → U x
  disjoint : apart A U
  linking : Attach p u.link U M
  keep : ∀ x, T x → U x
  free : ∀ x, T x → x < base

def parent (child : I → Record E) (M : B → Rel Nat) :=
  result (fun i => (child i).D) M

theorem one (stage : Stage p a A M child U T base)
    (input : ∀ i, Holds p (child i) (table i)) (disk : Disk c T p L XW)
    (K : Bool → List (List E)) (hidden : List (List E)) :
    ∃ out, Holds p ⟨L,parent child M,T,base,total c,false,hidden,K⟩ out := by
  have off : ∀ i, pairOnly (Picks g zero i) :=
    fun _ => .inl (fun _ s => Bool.false_ne_true s.2)
  obtain ⟨P,Q,t,h⟩ := request (to_store input stage.fits) off
  let l := fun _ : B => false
  have physical := parts_cover l stage.linking
      (support_cover (fun i => (h i).real) stage.disjoint)
  have code := parts_cover l stage.linking (support_cover (fun i => (h i).code)
      (private_areas stage.reserved stage.terms))
  have saved := exact_parts (fun i => (h i).implements) M l
  have acts : InGraph (plain (join (parts P M l))) p L := by
    rintro x y ⟨b,d,i|j,e⟩
    · obtain ⟨w,k,s,_⟩ := (h i).respects _ _ e
      exact ⟨w,(a.old i _ k).2,s⟩
    · exact ⟨_,a.active j,stage.linking.via j x y e.1⟩
  obtain ⟨out,h',lim,ok⟩ := one_face physical code saved stage.keep disk acts stage.free
  have eq : plain (join (parts P M l)) = parent child M := by
    rw [assembled,show (fun i => plain (P i)) = (fun i => (child i).D) from
      funext (fun i => (h i).net)]; rfl
  rw [eq] at acts ok
  exact ⟨out,disk_record h' lim acts ok rfl⟩

variable [DecidableEq F] [DecidableEq I]
    {q : F → List E} {f : Bool → F} {W : List F}
    {d : Ends F E} {b : Bool → Nat}

theorem two (stage : Stage p a A M child U T base)
    (input : ∀ i, Holds p (child i) (table i))
    (pl : Plane p d L) (z : Chart c T p d L f W q b K)
    (exp : Expansion u q K) (exposed : ∀ j, ∃ x, g.face x = f j) :
    ∃ out, Holds p ⟨L,parent child M,T,base,total c,true,W.map q,K⟩ out := by
  obtain ⟨out,ok⟩ := merge (to_store input stage.fits) stage.disjoint
    (private_areas stage.reserved stage.terms) stage.linking stage.keep pl z exp exposed stage.free
  exact ⟨out,to_record ok⟩

variable [DecidableEq V] [DecidableEq J] {P : Ends V E} {D : Ends J E}
    {all : List E} {vs : List V} {fs : List J} {i : J → F} {j : V → Nat}
    {keep : E → Bool}

theorem in_drawing (sphere : Sphere P D all vs fs) (identify : Collapse D all keep i)
    (lab : Inject j) (a : Partition u (all.filter keep))
    (stage : Stage (relabel P j) a A M child U T base)
    (input : ∀ i, Holds (relabel P j) (child i) (table i))
    (z : Chart c T (relabel P j) (relabel D i) (all.filter keep) f W q b K)
    (exp : Expansion u q K) (exposed : ∀ j, ∃ x, g.face x = f j) :
    ∃ out, Holds (relabel P j)
       ⟨all.filter keep,parent child M,T,base,total c,true,W.map q,K⟩ out :=
  two stage input (sphere.restrict identify (z.faces true) lab) z exp exposed

end Reach.Ribbons
