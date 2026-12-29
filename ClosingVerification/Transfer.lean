module

public import ClosingVerification.FiberBox
public import ClosingVerification.FiberCone
public import ClosingVerification.FilterNominal

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Transfer of the strict base and fiber inequalities to the product of spheres.
We separate the two closed strips by labels which are locally constant on the
strips. The closure of the bounded region stays away from the equator. -/

noncomputable section
open Set Filter Topology
namespace Closing.Local.Escape
open Global Filtration

structure Labels (b : Box) where
  side : M → Bool
  out : Set M
  out_open : IsOpen out
  inside : ∀ q, cylinder (b.strip q) ⊆ interior {x | side x = q}
  cover : cylinder (b.strip false) ⊆ out
  buffer : closure out ⊆ interior {x | side x = false}

theorem labels_exist (b : Box) : Nonempty (Labels b) := by
  classical
  have hf := cyl_closed (b.stripComp false)
  have ht := cyl_closed (b.stripComp true)
  have hd : cylinder (b.strip false) ⊆ (cylinder (b.strip true))ᶜ := by
    intro x hx hy
    obtain ⟨a,ha,he⟩ := mem_cyl hx
    exact disjoint_left.mp b.disj ha (cyl_spec.mp (he ▸ hy : intoM (a,x.2) ∈ _))
  obtain ⟨U,ho,hi,hu⟩ := normal_exists_closure_subset hf ht.isOpen_compl hd
  obtain ⟨V,hv,hiv,hv'⟩ := normal_exists_closure_subset hf ho hi
  let side (x : M) := decide (x ∉ U)
  have hl : U ⊆ interior {x | side x = false} := by
    refine interior_maximal ?_ ho
    intro x hx
    simp [side,hx]
  refine ⟨⟨side,V,hv,?_,hiv,hv'.trans hl⟩⟩
  rintro (_ | _)
  · exact hi.trans hl
  · have hi' : cylinder (b.strip true) ⊆ (closure U)ᶜ :=
      fun _ hx hy => hu hy hx
    refine hi'.trans (interior_maximal ?_ isClosed_closure.isOpen_compl)
    intro x hx
    have hn : x ∉ U := fun h => hx (subset_closure h)
    simp [side,hn]

namespace Labels
variable {b : Box} (a : Labels b) (s : Stage) (C : Fin 4 → Collar) (R : ℝ)

def band (q : Bool) := {x | a.side x = q}
def liftCone (P : Bool → Block → Prop) :=
  ⋃ q, closure (a.band q) ∩ {x : M | P q (coords x.2)}
def north := {x : M | 0 < (coords x.2).1}
def zone := (cylinder b.D \ cylinder b.E) \ (a.liftCone (F R) ∪ a.liftCone (B R))
def crossing := (a.zone R ∩ north) ∩ a.band true ∩ (s.map ⁻¹' a.out)
def pairZone (C : Fin 4 → Collar) := ⋃ i,
  (cylinder (C i).U ∩ a.band (source i)) ×ˢ a.band (target i)
def regions : Regions M where
  D := cylinder b.D
  E := cylinder b.E
  F := a.liftCone (F R)
  B := a.liftCone (B R)
  firstCopy := north
  side := a.side
  collar := a.pairZone C
  O := interior (a.crossing s R)

variable {a s C R}
variable {x : M} {q j : Bool}

theorem band_eq (h : x ∈ interior (a.band q)) : a.side x = q := interior_subset h

theorem label_unique (hq : x ∈ interior (a.band q))
    (hj : x ∈ closure (a.band j)) : q = j := by
  obtain ⟨y,hy,hj'⟩ := mem_closure_iff.mp hj _ isOpen_interior hq
  exact (band_eq hy).symm.trans hj'

theorem cone_closed {P : Bool → Block → Prop} (hp : ∀ q, IsClosed {v | P q v}) :
    IsClosed (a.liftCone P) :=
  isClosed_iUnion_of_finite fun q =>
    isClosed_closure.inter ((hp q).preimage (coord_cont.comp continuous_snd))

theorem cone_iff {P : Bool → Block → Prop} (hx : x ∈ interior (a.band q)) :
    x ∈ a.liftCone P ↔ P q (coords x.2) := by
  constructor
  · intro h
    obtain ⟨j,hj,hp⟩ := mem_iUnion.mp h
    rwa [label_unique hx hj]
  · exact fun h => mem_iUnion.mpr ⟨q,subset_closure (interior_subset hx),h⟩

theorem cone_int {P Q : Bool → Block → Prop} (hx : x ∈ interior (a.band q))
    (ho : IsOpen {v | Q q v}) (hq : Q q (coords x.2)) (h : ∀ v, Q q v → P q v) :
    x ∈ interior (a.liftCone P) := by
  refine interior_maximal ?_
    (isOpen_interior.inter (ho.preimage (coord_cont.comp continuous_snd))) ⟨hx,hq⟩
  exact fun y hy => (cone_iff hy.1).mpr (h _ hy.2)

theorem north_open : IsOpen north :=
  isOpen_lt continuous_const (coord_cont.comp (continuous_snd (X := S3))).fst

theorem strip_cover (h : x ∈ closure (cylinder b.D \ cylinder b.E)) :
    ∃ q, x ∈ cylinder (b.strip q) := by
  have hc := (cyl_closed (b.stripComp false)).union (cyl_closed (b.stripComp true))
  have hi : cylinder b.D \ cylinder b.E ⊆
      cylinder (b.strip false) ∪ cylinder (b.strip true) := by
    intro z hz
    obtain ⟨p,hp,he⟩ := mem_cyl hz.1
    have hn : p ∉ b.E := fun h' => hz.2 (he.symm ▸ cyl_spec.mpr h')
    rw [he]
    exact (b.cover ⟨hp,hn⟩).imp cyl_spec.mpr cyl_spec.mpr
  exact (closure_minimal hi hc h).elim (fun h' => ⟨false,h'⟩) (fun h' => ⟨true,h'⟩)

def innerBand (R : ℝ) (q : Bool) (v : Block) := max (up q v) (down q v) ≤ edge R v

theorem zone_bound (h : x ∈ closure (a.zone R)) (hx : x ∈ interior (a.band q)) :
    innerBand R q (coords x.2) := by
  apply (cone_iff hx (P := innerBand R)).mp
  have hc : IsClosed (a.liftCone (innerBand R)) :=
    cone_closed (fun j => isClosed_le ((continuous_up j).max (continuous_down j))
      (continuous_edge R))
  refine closure_minimal ?_ hc h
  intro y hy
  obtain ⟨j,hj⟩ := strip_cover (b := b) (x := y) (subset_closure hy.1)
  apply (cone_iff (a.inside j hj)).mpr
  unfold innerBand
  by_contra! he
  apply hy.2
  rcases le_total (up j (coords y.2)) (down j (coords y.2)) with hm | hm
  · rw [max_eq_right hm] at he
    exact Or.inr ((cone_iff (a.inside j hj)).mpr ⟨hm,he.le⟩)
  · rw [max_eq_left hm] at he
    exact Or.inl ((cone_iff (a.inside j hj)).mpr ⟨hm,he.le⟩)

theorem safe_pos (hr : 0 < R) (h : x ∈ closure (a.zone R ∩ north))
    (hx : x ∈ interior (a.band q)) : 0 < (coords x.2).1 := by
  have hc : IsClosed {x : M | 0 ≤ (coords x.2).1} :=
    isClosed_le continuous_const (coord_cont.comp continuous_snd).fst
  have hn : 0 ≤ (coords x.2).1 := closure_minimal (s := a.zone R ∩ north) (fun y hy => (show 0 < (coords y.2).1 from hy.2).le) hc h
  refine lt_of_le_of_ne hn (fun h' => ?_)
  have hb := zone_bound (closure_mono inter_subset_left h) hx
  have he : edge R (coords x.2) = 0 := by simp [edge,← h']
  have h₀ : edge R (coords x.2) ≤ max (up q (coords x.2)) (down q (coords x.2)) := by
    rw [he]
    apply le_max_of_le_left
    cases q <;> exact norm_nonneg _
  exact not_lt_of_ge (le_trans hb (le_of_eq he)) (positive hr (coord_ne _) h₀)

theorem arrow (h : BaseConditions b s.data.H C)
    (hx : x ∈ cylinder (b.strip q)) (hy : s.map x ∈ cylinder (b.strip j)) :
    ∃ i y, y ∈ (C i).K ∧ source i = q ∧ target i = j ∧ x = intoM (y,x.2) ∧
      s.map x = intoM (s.data.H.symm y,s.fibers y x.2) := by
  obtain ⟨y,hq,he⟩ := mem_cyl hx
  have hm : s.map x = intoM (s.data.H.symm y,s.fibers y x.2) :=
    (congrArg s.map he).trans (s.compact_map.choose_spec.2.1 (y,x.2))
  have hj : s.data.H.symm y ∈ b.strip j :=
    cyl_spec.mp (hm ▸ hy : intoM (s.data.H.symm y,s.fibers y x.2) ∈ _)
  have hq' := h.arms q j _ hj (by rwa [s.data.H.apply_symm_apply])
  rw [s.data.H.apply_symm_apply] at hq'
  obtain ⟨i,hi⟩ := hq'
  exact ⟨i,y,hi.1,hi.2.1,hi.2.2,he,hm⟩

def FiberConditions (s : Stage) (C : Fin 4 → Collar) (R : ℝ) :=
  ∀ i y, y ∈ (C i).K → Preserves R (source i) (target i) (s.fibers y)

theorem pair (a : Labels b) (h : BaseConditions b s.data.H C) (hp : FiberConditions s C R)
    (hx : x ∈ closure (cylinder b.D \ cylinder b.E))
    (hy : s.map x ∈ closure (cylinder b.D \ cylinder b.E)) :
    ∃ q j, x ∈ interior (a.band q) ∧ s.map x ∈ interior (a.band j) ∧
      Carries R q j (coords x.2) (coords (s.map x).2) ∧
      (x,s.map x) ∈ interior (a.pairZone C) := by
  obtain ⟨q,hq⟩ := strip_cover hx
  obtain ⟨j,hj⟩ := strip_cover hy
  obtain ⟨i,y,hi,rfl,rfl,he,hm⟩ := arrow h hq hj
  refine ⟨_,_,a.inside _ hq,a.inside _ hj,?_,?_⟩
  · rw [hm]
    exact hp i y hi x.2
  · have hn : x ∈ interior (cylinder (C i).U) := by
      rw [he]
      exact cyl_int (by rw [(C i).opened.interior_eq]; exact (C i).inside hi)
    apply interior_mono (subset_iUnion
      (fun i => (cylinder (C i).U ∩ a.band (source i)) ×ˢ a.band (target i)) i)
    rw [interior_prod_eq,interior_inter]
    exact ⟨⟨hn,a.inside _ hq⟩,a.inside _ hj⟩

variable (a s C R)

theorem openSet : IsOpen (a.regions s C R).O := isOpen_interior

theorem inside_safe : (a.regions s C R).O ⊆ (a.regions s C R).safe :=
  fun _ h => (interior_subset (s := a.crossing s R) h).1.1

theorem marked : ∀ x ∈ (a.regions s C R).O, (a.regions s C R).side x = true :=
  fun _ h => (interior_subset (s := a.crossing s R) h).1.2

theorem strict (hr : 0 < R) (h : BaseConditions b s.data.H C) (hp : FiberConditions s C R) :
    (a.regions s C R).Strict (s.map : M → M) := by
  intro x
  refine ⟨pull_box s b.Dcomp h.box x,pull_box s b.Ecomp h.gaps x,?_,?_,?_⟩
  · intro hx hy
    obtain ⟨q,j,hq,hj,hc,_⟩ := a.pair h hp hx hy
    constructor
    · intro hx'
      have hx'' : x ∈ a.liftCone (F R) :=
        closure_minimal (Subset.rfl) (cone_closed (fun q => F_closed q R)) hx'
      exact cone_int (Q := F' R) hj (F_open j R) (hc.1 ((cone_iff hq).mp hx''))
        (fun _ he => ⟨he.1.le,he.2.le⟩)
    · intro hy'
      have hy'' : s.map x ∈ a.liftCone (B R) :=
        closure_minimal (Subset.rfl) (cone_closed (fun q => B_closed q R)) hy'
      exact cone_int (Q := B' R) hq (B_open q R) (hc.2.1 ((cone_iff hj).mp hy''))
        (fun _ he => ⟨he.1.le,he.2.le⟩)
  · intro hx hy
    obtain ⟨q,j,hq,hj,hc,ht⟩ := a.pair h hp (closure_mono (s := a.zone R ∩ north) (fun _ h' => h'.1.1) hx)
      (closure_mono (s := a.zone R) (fun _ h' => h'.1) hy)
    exact ⟨by change s.map x ∈ interior north; rw [north_open.interior_eq]
              exact hc.2.2 (safe_pos hr hx hq),ht⟩
  · intro hx
    apply a.buffer
    have hsub : (a.regions s C R).O ⊆ s.map ⁻¹' a.out :=
      fun _ h' => (interior_subset (s := a.crossing s R) h').2
    exact closure_minimal (hsub.trans (preimage_mono subset_closure))
      (isClosed_closure.preimage s.map.homeo.continuous) hx

theorem mem_O (hd : x ∈ interior (cylinder b.D)) (he : x ∉ cylinder b.E)
    (hx : x ∈ cylinder (b.strip true)) (hy : s.map x ∈ cylinder (b.strip false))
    (hn : 0 < (coords x.2).1)
    (hb : max (up true (coords x.2)) (down true (coords x.2)) < edge R (coords x.2)) :
    x ∈ (a.regions s C R).O := by
  have hi := a.inside true hx
  have hf : x ∉ a.liftCone (F R) := fun h =>
    not_le.mpr (lt_of_le_of_lt (le_max_left _ _) hb) ((cone_iff hi).mp h).2
  have hg : x ∉ a.liftCone (B R) := fun h =>
    not_le.mpr (lt_of_le_of_lt (le_max_right _ _) hb) ((cone_iff hi).mp h).2
  have hc : IsClosed (a.liftCone (F R) ∪ a.liftCone (B R)) :=
    (cone_closed (fun q => F_closed q R)).union (cone_closed (fun q => B_closed q R))
  change x ∈ interior (a.crossing s R)
  simp only [crossing,zone,sdiff_eq,interior_inter,(cyl_closed b.Ecomp).isOpen_compl.interior_eq,
    hc.isOpen_compl.interior_eq,north_open.interior_eq,
    (a.out_open.preimage s.map.homeo.continuous).interior_eq]
  exact ⟨⟨⟨⟨⟨hd,he⟩,fun h => h.elim hf hg⟩,hn⟩,hi⟩,a.cover hy⟩

def localBound (b : Box) (q : Bool) (R : ℝ) (x : M) :=
  x ∈ cylinder (b.strip q) ∧ 0 < (coords x.2).1 ∧ innerBand R q (coords x.2)

theorem domain_bound (hr : 0 < R) (hx : x ∈ closure ((a.regions s C R).safe ∩ a.band q)) :
    localBound b q R x := by
  have hs : x ∈ closure (a.zone R ∩ north) := closure_mono inter_subset_left hx
  obtain ⟨j,hj⟩ := strip_cover (b := b) (x := x)
    (closure_mono (s := a.zone R ∩ north) (fun _ h => h.1.1) hs)
  have he : j = q := label_unique (a.inside _ hj) (closure_mono inter_subset_right hx)
  subst j
  exact ⟨hj,safe_pos hr hs (a.inside _ hj),
    zone_bound (closure_mono inter_subset_left hs) (a.inside _ hj)⟩

/-- The nominal tests need only be checked on the actual arrows in the two
closed strips, at positive height and with both affine sizes at most R. -/
theorem nominal (hr : 0 < R) (h : BaseConditions b s.data.H C)
    (c : Charts M) (G : Concrete.V → Homogeneous.Out) (K : Set Concrete.V) (δ : ℝ)
    (ht : ∀ i y v, y ∈ (C i).K →
      localBound b (source i) R (intoM (y,v)) →
      localBound b (target i) R (intoM (s.data.H.symm y,s.fibers y v)) →
      (intoM (y,v),intoM (s.data.H.symm y,s.fibers y v)) ∈ c.test G K δ (source i) (target i)) :
    c.Nominal G K δ (a.regions s C R) (s.map : M → M) := by
  intro q j x hx
  let r := a.regions s C R
  have hs : Charts.domain r q j ⊆ closure ((r.safe ∩ a.band q) ×ˢ (r.safe ∩ a.band j)) :=
    closure_mono fun _ h' => ⟨⟨h'.1,h'.2.2.2.1⟩,h'.2.1,h'.2.2.2.2⟩
  have hp := hs hx
  rw [closure_prod_eq] at hp
  have hq := a.domain_bound s C R hr hp.1
  have hj := a.domain_bound s C R hr hp.2
  obtain ⟨i,y,hi,rfl,rfl,he,hm⟩ := arrow h hq.1 hj.1
  exact (show (x,s.map x) = (intoM (y,x.2),intoM (s.data.H.symm y,s.fibers y x.2))
    from Prod.ext he hm) ▸ ht i y x.2 hi (he ▸ hq) (hm ▸ hj)

#print axioms labels_exist
#print axioms strict
#print axioms mem_O
#print axioms nominal
end Labels
end Closing.Local.Escape

