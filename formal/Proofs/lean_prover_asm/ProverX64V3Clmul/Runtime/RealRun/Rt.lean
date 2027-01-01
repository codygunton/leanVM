module

public import ProverX64V3Clmul.Runtime.RealRun.State
public import ProverX64V3Clmul.Runtime.RealRun.Kinds

/-!
# The runtime's ghost state at a stop, and `RtPre`

The record holds no `RtState`; the checks choose one (`Stop.σ`), and print the choice:

- `live`: the stop's live blocks (`heap.live`, from the trace of the allocator);
- `own`: the bytes of data regions that are neither the program's file nor a thread's stack, outside the live blocks:
  the C library's and the loader's data, the heap's free memory and bookkeeping, the threads' blocks of thread-local
  storage;
- `tls 0`: the arriving thread's `fs_base` when it is the first thread, `tls i` the `i`-th thread's in the record's order
  (the arriving thread first, then by creation); `thr`, `arg`: `0`.

`rtPreB` checks every conjunct of `RtPre rt S σ m` but the runtime's invariant `rt.Inv σ m.dmem`, which no record decides
(`rtPre_of` takes it).
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64
open ProverAsm.Statement.Commit.X64 (RegionsApart InRegions)

@[expose] public section

/-- The name of the program's file: the region at the load address. -/
def Rec.progName (R : Rec) (s : Stop) : String :=
  ((s.regions.find? fun g ↦ g.base == R.base).map (·.name)).getD ""

/-- The regions of the runtime's memory: data regions not of the program's file, not a thread's stack. -/
def Stop.ownRanges (R : Rec) (s : Stop) : List (BitVec 64 × Nat) :=
  (s.dataRegions.filter fun g ↦ g.name != R.progName s && !s.threads.any fun t ↦
      decide (t.stackLo ≤ g.base ∧ g.base < t.stackHi)).map
    fun g ↦ (BitVec.ofNat 64 g.base, g.size)

/-- **The ghost state chosen at the stop.** -/
def Stop.σ (R : Rec) (s : Stop) : RtState where
  own := fun p ↦ InRegions (s.ownRanges R) p ∧ ¬ InRegions ((s.liveBV).getD []) p
  live := (s.liveBV).getD []
  tls := fun i ↦ BitVec.ofNat 64 ((s.threads[i]?.map (·.fsBase)).getD 0)
  thr := fun _ ↦ 0
  arg := fun _ ↦ 0

/-- The choice, for the ghosts column. -/
def Stop.σText (R : Rec) (s : Stop) : String :=
  s!"σ.live: {((s.liveBV).getD []).length} traced blocks; σ.own: {(s.ownRanges R).length} data regions off the \
    program's file and the stacks, minus the live blocks; σ.tls i: the i-th thread's fs_base"

/-- **`RtPre` at the stop, but the runtime's invariant**, for `S` bytes of stack, the ghost state `Stop.σ`. -/
def rtPreB [Kraken.Labels] (R : Rec) (s : Stop) (S : Nat) : Bool :=
  let L := (s.liveBV).getD []
  let own := s.ownRanges R
  let stk := [(s.reg .rsp - BitVec.ofNat 64 S, S + 8)]
  s.live.isSome && stackB s S && liveDisjointB L && liveMappedB s L &&
    regionsApartB stk own &&
    runtimeSyms.all (fun l ↦ slotBoundB s l && noWrapB (gotAddr l) 8) &&
    regionsApartB runtimeGotRanges own && regionsApartB L runtimeGotRanges &&
    runtimeSyms.Pairwise (fun l l' ↦ apartB (gotAddr l) 8 (gotAddr l') 8 = true) &&
    regionsApartB stk runtimeGotRanges

end

public section

/-- A byte of a block is in it. -/
theorem inRange_add {a : BitVec 64} {n i : Nat} (hn : n < 2 ^ 64) (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- **`rtPreB` gives `RtPre`**, given the runtime's invariant of the chosen state. -/
theorem rtPre_of [Kraken.Labels] {R : Rec} {s : Stop} {S : Nat} {rt : Runtime} (h : rtPreB R s S = true)
    (hinv : rt.Inv (s.σ R) s.data.dmem) : RtPre rt S (s.σ R) s.data := by
  simp only [rtPreB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hst⟩, hdis⟩, hmap⟩, hso⟩, hslot⟩, hgo⟩, hlg⟩, hpw⟩, hsg⟩ := h
  have hmap' := liveMapped_of (σ := s.σ R) hmap
  refine ⟨stack_of hst, hinv, ⟨?_, liveDisjoint_of (σ := s.σ R) hdis, hmap'⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro b hb i hi ho
    exact ho.2 ⟨b, hb, inRange_add (by have := (hmap' b hb).2.2.2.1; omega) hi⟩
  · intro p hp ho
    exact regionsApart_of hso p ⟨_, List.mem_singleton_self _, by rwa [scratchRet, Stop.rsp_data] at hp⟩ ho.1
  · intro l hl
    have := hslot l hl
    exact ⟨wordAt_of this.1, noWrap_of this.2, fun i hi ho ↦
      regionsApart_of hgo _ ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (by omega) hi⟩ ho.1⟩
  · intro b hb l hl i hi hin
    exact regionsApart_of hlg _ ⟨b, hb, hin⟩ ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (by omega) hi⟩
  · exact hpw.imp fun h ↦ apart_of h
  · intro l hl i hi hs
    exact regionsApart_of hsg _ ⟨_, List.mem_singleton_self _, by rwa [scratchRet, Stop.rsp_data] at hs⟩
      ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (by omega) hi⟩

end

end ProverX64V3Clmul.Runtime.RealRun
