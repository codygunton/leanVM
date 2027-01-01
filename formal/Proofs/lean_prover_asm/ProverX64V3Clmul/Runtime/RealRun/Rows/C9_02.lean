module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import ProverAsm.Witness.X64.BlockLanes.Pieces

/-!
# C9.02

`ProverFv.Draft.C9.RoundZeroTranspose` (a draft, text only): the two loops that slice a block's inputs into bits, placed anywhere, meet `SliceSpec rt k` and `BlSliceSpec k`. The row checks the preconditions, which are
inside the two contracts, at the first arrival at the loops:

- `c1`, the stop `slice`: directive 98 of `witness::run`'s trampoline, a block with inputs. Without a KECCAK row no block has one, and the stop is not reached (the trace `plain`).
- `c2`, the stop `zeros`: directive 62 of `block_lanes_into`, the padding block. It is reached only if blocks follow those of the inputs: not in the trace `keccak`, whose 128 rows are in the one block that there is.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime. No premise reads it.
- `kRun`, `kPad : ℕ`: where the two functions are placed on the record's host.
- `Rd`, `Wr : BitVec 64 → Prop`: what the piece may read and write, any sets that `SliceIn` allows. Chosen: the least ones, the bytes of `sliceRd` and `sliceWr`.
- `m : MachineData`: the state at the stop. `st : BitVec 64` (`c2`): RBX.

What the theorem claims: from the stop the run gets to directive 507 (372) with the state sliced. No premise is hidden in it.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Witness.X64.Lanes ProverAsm.Witness.X64.Tramp ProverAsm.Witness.X64.BlockLanes.Into
open ProverAsm.Statement (tableAlign)
open ProverAsm.Statement.X64
open ProverAsm.Statement.Commit.X64 (InRegions)

@[expose] public section

/-- RSP 32-aligned and the `n` bytes from it mapped (`FrameOk`, `BlFrameOk`). -/
def alignedFrameB (s : Stop) (n : Nat) : Bool := decide ((s.reg .rsp).toNat % 32 = 0) && mappedAtB s (s.reg .rsp) n && noWrapB (s.reg .rsp) n

/-- `sliceInputs`: R14 and the word at `104(%rsp)`. -/
def sliceInputsOf (s : Stop) : BitVec 64 := s.reg .r14 + BitVec.ofNat 64 (wordVal s (s.reg .rsp + BitVec.ofNat 64 104) 8)

/-- The block's inputs. -/
def sliceInpR (s : Stop) : BitVec 64 × Nat := (sliceInputsOf s, 200 * (s.reg .rbx).toNat)

def sliceStR (s : Stop) : BitVec 64 × Nat := (s.reg .r13, stateBytes)

def sliceFrR (s : Stop) : BitVec 64 × Nat := (s.reg .rsp, frameBytes)

section
variable [Kraken.Labels]

def tablesRegions (ts : List Table) : List (BitVec 64 × Nat) := ts.map fun t ↦ (tableAddr t, t.2.1.length)

/-- `TablesIn`. -/
def tablesInB (s : Stop) (ts : List Table) : Bool :=
  ts.all fun t ↦ bytesB s (tableAddr t) t.2.1 && noWrapB (tableAddr t) t.2.1.length && decide ((tableAddr t).toNat % t.2.2 = 0)

/-- `Wr`: the frame and the state. -/
def sliceWr (s : Stop) : List (BitVec 64 × Nat) := [sliceFrR s, sliceStR s]

/-- `Rd`: these, the inputs and the constants. -/
def sliceRd (s : Stop) : List (BitVec 64 × Nat) := sliceWr s ++ sliceInpR s :: tablesRegions runTables

/-- `SliceIn`, for `Rd` and `Wr` the bytes of these regions. -/
def sliceInB (s : Stop) : Bool :=
  fits s.dataRegions && (sliceWr s).all (fun r ↦ insideB r.1 r.2 (sliceRd s) && insideB r.1 r.2 (sliceWr s)) && (sliceInpR s :: tablesRegions runTables).all fun r ↦ insideB r.1 r.2 (sliceRd s)

/-- `TableOff` of each table of the list, `W` the regions `rs`. -/
def tablesOffB (s : Stop) (ts : List (Label × List UInt8)) (rs : List (BitVec 64 × Nat)) : Bool :=
  ts.all fun t ↦ let a := (Kraken.label! t.1).toBitVec
    bytesB s a t.2 && noWrapB a t.2.length && decide (a.toNat % tableAlign t.1 = 0) && regionsApartB [(a, t.2.length)] rs

end

/-- The state is zero: `BufIs` of `12800` words. -/
def zeroStateB (s : Stop) (a : BitVec 64) : Bool := allBelow (fun k ↦ wordAtB s (a + BitVec.ofNat 64 (8 * k)) 8 0) 12800

end

public section

theorem alignedFrame_of {s : Stop} {n : Nat} (h : alignedFrameB s n = true) : (rspOf s.data).toNat % 32 = 0 ∧ Mapped s.data.dmem (rspOf s.data) n ∧ NoWrap (rspOf s.data) n := by
  simp only [alignedFrameB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Stop.rsp_data]
  exact ⟨h.1.1, mappedAt_of h.1.2, noWrap_of h.2⟩

theorem sliceInputs_eq {s : Stop} (hf : fits s.dataRegions = true) : sliceInputs s.data = sliceInputsOf s := by
  unfold sliceInputs sliceInputsOf ProverAsm.Witness.X64.Tramp.frameWord
  rw [wordOf_data hf, Stop.rsp_data, Stop.reg_data]

theorem zeroState_of {s : Stop} {a : BitVec 64} (h : zeroStateB s a = true) : BufIs s.data.dmem a 12800 fun _ ↦ 0 :=
  fun k hk ↦ wordAt_of (allBelow_iff.mp h k hk)

section
variable [Kraken.Labels]

theorem inTables_iff {ts : List Table} {p : BitVec 64} : InTables ts p ↔ InRegions (tablesRegions ts) p := by
  simp only [InTables, InRegions, tablesRegions, List.mem_map, exists_exists_and_eq_and]

theorem tablesIn_of {s : Stop} {ts : List Table} (h : tablesInB s ts = true) : TablesIn s.data.dmem ts := fun t ht ↦ by
  have := List.all_eq_true.mp h t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨bytes_of this.1.1, noWrap_of this.1.2, this.2⟩

theorem tablesOffState_of {s : Stop} (h : regionsApartB (tablesRegions runTables) [sliceStR s, sliceFrR s] = true) :
    ∀ p, InTables runTables p → ¬ InRange (reg s.data .r13) stateBytes p ∧ ¬ InRange (rspOf s.data) frameBytes p := fun p hp ↦ by
  have h := regionsApart_of h p (inTables_iff.mp hp)
  rw [Stop.reg_data, Stop.rsp_data]
  exact ⟨fun hx ↦ h ⟨_, List.mem_cons_self .., hx⟩, fun hx ↦ h ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), hx⟩⟩

theorem sliceIn_of {s : Stop} (h : sliceInB s = true) : SliceIn (InRegions (sliceRd s)) (InRegions (sliceWr s)) s.data := by
  simp only [sliceInB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hf, hw⟩, hr⟩ := h
  have hF := hw (sliceFrR s) (List.mem_cons_self ..)
  have hS := hw (sliceStR s) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hI := hr (sliceInpR s) (List.mem_cons_self ..)
  have hb : (s.reg .rbx).toNat < 2 ^ 64 := (s.reg .rbx).isLt
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun q hq ↦ ?_⟩
  · rw [Stop.rsp_data]
    have := inRange_add (a := s.reg .rsp) (show frameBytes < 2 ^ 64 by decide) hi
    exact ⟨inside_of hF.1 this, inside_of hF.2 this⟩
  · rw [Stop.reg_data]
    have := inRange_add (a := s.reg .r13) (show stateBytes < 2 ^ 64 by decide) hi
    exact ⟨inside_of hS.1 this, inside_of hS.2 this⟩
  · rw [sliceInputs_eq hf]
    rw [Stop.reg_data] at hi
    refine inside_of hI ?_
    show (sliceInputsOf s + BitVec.ofNat 64 i - sliceInputsOf s).toNat < _
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
  · obtain ⟨r, hr', hq⟩ := inTables_iff.mp hq
    exact inside_of (hr r (List.mem_cons_of_mem _ hr')) hq

theorem tablesOff_of {s : Stop} {ts : List (Label × List UInt8)} {rs : List (BitVec 64 × Nat)} (h : tablesOffB s ts rs = true) :
    ∀ t ∈ ts, TableOff s.data.dmem t (InRegions rs) := fun t ht ↦ by
  have := List.all_eq_true.mp h t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨bytes_of this.1.1.1, noWrap_of this.1.1.2, this.1.2, fun i hi ↦ regionsApart_of this.2 _ ⟨_, List.mem_singleton_self _, ?_⟩⟩
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- The last premise of `BlSlicePre` on the constants. -/
theorem blTables_of {s : Stop} (h : tablesOffB s sliceTables [(s.reg .rbx, stateBytes), (s.reg .rsp, blFrameBytes)] = true) :
    ∀ t ∈ sliceTables, TableOff s.data.dmem t fun p ↦ InRange (s.reg .rbx) stateBytes p ∨ InRange (rspOf s.data) blFrameBytes p := fun t ht ↦ by
  obtain ⟨h1, h2, h3, h4⟩ := tablesOff_of h t ht
  refine ⟨h1, h2, h3, fun i hi hx ↦ h4 i hi ?_⟩
  rw [Stop.rsp_data] at hx
  exact hx.elim (fun hx ↦ ⟨_, List.mem_cons_self .., hx⟩) fun hx ↦ ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), hx⟩

end

end

namespace Rows

@[expose] public section

def rowC9_02 : Row :=
  let run := symOf runCode; let bl := symOf blCode
  let slice := s!"{run}@98"; let zeros := s!"{bl}@62"
  let text := fun (s : Stop) ↦ s!"rsp {s.reg .rsp}, state {s.reg .r13}, inputs {sliceInputsOf s}, {s.reg .rbx} of them"
  let zext := fun (s : Stop) ↦ s!"rsp {s.reg .rsp}, state {s.reg .rbx}"
  { id := "C9.02"
    thm := "ProverFv.Draft.C9.RoundZeroTranspose"
    work := ["C9.02"]
    stops := [{ id := slice, sym := some run, directive := some 98 }, { id := zeros, sym := some bl, directive := some 62 }]
    premises := [
      RealRun.placedAt "c1:Placed" slice runCode,
      atHost slice "+ c1: the stop is at kRun + 98" (fun h s ↦ letI : Host := h; (placeOf runCode).any fun k ↦ pcB s (k + 98)) fun _ s ↦ s!"pc {s.pc}",
      atHost slice "c1:SliceIn" (fun h s ↦ letI : Host := h; sliceInB s) (fun _ ↦ text) "Rd, Wr: the bytes that SliceIn names, no more",
      atStop slice "c1:SlicePre.FrameOk" (fun s ↦ alignedFrameB s frameBytes) text,
      atStop slice "c1:SlicePre.le" (fun s ↦ decide ((s.reg .rbx).toNat ≤ 512)) text,
      atStop slice "c1:SlicePre.Mapped" (fun s ↦ mappedAtB s (s.reg .r13) stateBytes) text,
      atStop slice "c1:SlicePre.NoWrap" (fun s ↦ noWrapB (s.reg .r13) stateBytes) text,
      atStop slice "c1:SlicePre.Mapped#2" (fun s ↦ mappedAtB s (sliceInpR s).1 (sliceInpR s).2) text,
      atStop slice "c1:SlicePre.NoWrap#2" (fun s ↦ noWrapB (sliceInpR s).1 (sliceInpR s).2) text,
      atStop slice "c1:SlicePre.Apart" (fun s ↦ apartB (s.reg .r13) stateBytes (s.reg .rsp) frameBytes) text,
      atStop slice "c1:SlicePre.Apart#2" (fun s ↦ apartB (sliceInpR s).1 (sliceInpR s).2 (s.reg .r13) stateBytes) text,
      atStop slice "c1:SlicePre.Apart#3" (fun s ↦ apartB (sliceInpR s).1 (sliceInpR s).2 (s.reg .rsp) frameBytes) text,
      atHost slice "c1:SlicePre.TablesIn" (fun h s ↦ letI : Host := h; tablesInB s runTables) fun _ ↦ text,
      atHost slice "c1:SlicePre.forall" (fun h s ↦ letI : Host := h; regionsApartB (tablesRegions runTables) [sliceStR s, sliceFrR s]) fun _ ↦ text,
      RealRun.placedAt "c2:Placed" zeros blCode,
      atHost zeros "+ c2: the stop is at kPad + 62" (fun h s ↦ letI : Host := h; (placeOf blCode).any fun k ↦ pcB s (k + 62)) fun _ s ↦ s!"pc {s.pc}",
      atStop zeros "c2:BlSlicePre.BlFrameOk" (fun s ↦ alignedFrameB s blFrameBytes) zext,
      atStop zeros "c2:BlSlicePre.reg" (fun _ ↦ true) zext "st := RBX",
      atStop zeros "c2:BlSlicePre.Mapped" (fun s ↦ mappedAtB s (s.reg .rbx) stateBytes) zext,
      atStop zeros "c2:BlSlicePre.NoWrap" (fun s ↦ noWrapB (s.reg .rbx) stateBytes) zext,
      atStop zeros "c2:BlSlicePre.Apart" (fun s ↦ apartB (s.reg .rbx) stateBytes (s.reg .rsp) blFrameBytes) zext,
      atStop zeros "c2:BlSlicePre.BufIs" (fun s ↦ zeroStateB s (s.reg .rbx)) zext,
      atHost zeros "c2:BlSlicePre.forall" (fun h s ↦ letI : Host := h; tablesOffB s sliceTables [(s.reg .rbx, stateBytes), (s.reg .rsp, blFrameBytes)]) fun _ ↦ zext,
      atStop zeros "c2:BlSlicePre.CallRule" dfB zext] }

end

end Rows

end ProverX64V3Clmul.Runtime.RealRun
