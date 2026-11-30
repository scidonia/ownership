import CapCore.Context
import CapCore.Evidence
import Cap.Reconstruction

namespace CapCore

open _root_.Cap

/-- The abstract checker context agrees with the reconstruction state's current
active frontier: same denominator and length, and a bijection between current
capabilities and active leaves preserving id, range and share. -/
def Matches (c : Ctx) (s : Reconstruction.State) : Prop :=
  c.D = s.D ∧ c.len = s.len ∧
  (∀ cap ∈ c.caps, ∃ leaf,
      s.forest.findLeaf? ⟨cap.id⟩ = some leaf ∧
      leaf.id.val = cap.id ∧
      leaf.lo = cap.region.lo ∧ leaf.hi = cap.region.hi ∧
      leaf.q = cap.q ∧ leaf.state = .active ∧
      leaf.ceiling = .readWrite ∧ leaf.alloc = s.alloc ∧ leaf.hi ≤ s.len) ∧
  (∀ leaf ∈ s.forest.leaves, ∃ cap ∈ c.caps,
      leaf.id.val = cap.id ∧
      leaf.lo = cap.region.lo ∧ leaf.hi = cap.region.hi ∧
      leaf.q = cap.q ∧ leaf.state = .active ∧
      leaf.ceiling = .readWrite ∧ leaf.alloc = s.alloc ∧ leaf.hi ≤ s.len)

/-- Allocation establishes the bridge. -/
theorem new_matches_initial (a : AllocId) (n D root : Nat) (hD : 0 < D)
    (rootId disposalId : CapId) (hroot : rootId.val = root) :
    Matches (Ctx.new D n root hD)
      (Reconstruction.State.initial a n D hD rootId disposalId) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro cap hcap
    simp [Ctx.new] at hcap
    subst hcap
    refine ⟨{ id := rootId, alloc := a, lo := 0, hi := n,
              ordered := Nat.zero_le n, q := D, pos := hD,
              ceiling := .readWrite, state := .active }, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Reconstruction.State.initial, Reconstruction.Forest.findLeaf?, CapId.ext hroot]
    · exact hroot
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact Nat.le_refl n
  · intro leaf hleaf
    simp [Reconstruction.State.initial, Reconstruction.Forest.leaves] at hleaf
    subst hleaf
    refine ⟨{ id := root, region := ⟨0, 0, n⟩, q := D, pos := hD }, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Ctx.new]
    · exact hroot
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact Nat.le_refl n

/-- Allocation establishes the bridge to a state that satisfies the full
reconstruction invariant. -/
theorem new_matches_initial_inv (a : AllocId) (n D root : Nat) (hD : 0 < D)
    (rootId disposalId : CapId) (hroot : rootId.val = root) :
    Matches (Ctx.new D n root hD)
      (Reconstruction.State.initial a n D hD rootId disposalId) ∧
    (Reconstruction.State.initial a n D hD rootId disposalId).Inv :=
  ⟨new_matches_initial a n D root hD rootId disposalId hroot,
   Reconstruction.State.initial_inv a n D hD rootId disposalId⟩


/-- The frontier correspondence depends only on the forest, denominator and
length, so any state update that leaves those fields fixed preserves it. -/
theorem Matches.of_fields {c : Ctx} {s s' : Reconstruction.State}
    (hm : Matches c s) (hD : s'.D = s.D) (hlen : s'.len = s.len)
    (ha : s'.alloc = s.alloc) (hf : s'.forest = s.forest) : Matches c s' := by
  simpa [Matches, hD, hlen, ha, hf] using hm

/-- A successful reconstruction-state write changes only the heap, so the
abstract frontier correspondence is preserved. -/
theorem Matches.write {c : Ctx} {s s' : Reconstruction.State}
    {id : CapId} {off : Nat} {v : UInt8}
    (hm : Matches c s) (hw : s.write id off v = some s') : Matches c s' := by
  unfold Reconstruction.State.write at hw
  split at hw
  · simp at hw
  · rename_i leaf hfind
    split at hw
    · rename_i hguard
      cases hheap : s.heap.write? s.alloc off v with
      | none => simp [hheap] at hw
      | some h' =>
          simp only [hheap, Option.some.injEq] at hw
          subst s'
          exact Matches.of_fields hm rfl rfl rfl rfl
    · simp at hw



/-- An accepted abstract write has a corresponding successful reconstruction-state
write, and the frontier bridge survives it. -/
theorem write_exists {c : Ctx} {s : Reconstruction.State} {id off : Nat} {v : UInt8}
    (hm : Matches c s) (hw : c.writeAllowed id off = true) (hst : s.Storage) :
    ∃ s', s.write ⟨id⟩ off v = some s' ∧ Matches c s' := by
  obtain ⟨cap, hfind, hq, hlo, hhi⟩ := canWrite_of_writeAllowed hw
  have hmem : cap ∈ c.caps := by
    simpa [Ctx.find?] using List.mem_of_find?_eq_some hfind
  have hcapid : cap.id = id := by
    simpa [Ctx.find?] using List.find?_some hfind
  obtain ⟨leaf, hleaf, hid, hloLeaf, hhiLeaf, hqLeaf, hstate, hceil, halloc, hleafHi⟩ :=
    hm.2.2.1 cap hmem
  obtain ⟨xs, hlook, hlen⟩ := hst
  have hguard : s.WriteGuard leaf off := by
    refine ⟨hstate, ?_, hceil, halloc, ?_, ?_⟩
    · rw [hqLeaf, hq, hm.1]
    · rw [hloLeaf]; exact hlo
    · rw [hhiLeaf]; exact hhi
  have hlt : off < xs.length := by
    rw [hlen]
    omega
  have hwrite : ∃ h', s.heap.write? s.alloc off v = some h' := by
    refine ⟨{ bufs := Heap.updateList s.heap.bufs s.alloc (xs.set off v) }, ?_⟩
    unfold Heap.write?
    rw [hlook]
    simp [hlt]
  obtain ⟨h', hwrite⟩ := hwrite
  have hleaf' : Reconstruction.Forest.findLeaf? (⟨id⟩ : CapId) s.forest = some leaf := by
    simpa [hcapid] using hleaf
  refine ⟨{ s with heap := h' }, ?_, ?_⟩
  · unfold Reconstruction.State.write
    rw [hleaf']
    change (if h : s.WriteGuard leaf off then
        match s.heap.write? s.alloc off v with
        | some h' => some { s with heap := h' }
        | none => none
      else none) = some { s with heap := h' }
    rw [dite_eq_left hguard]
    simp [hwrite]
  · exact Matches.of_fields hm rfl rfl rfl rfl


end CapCore

