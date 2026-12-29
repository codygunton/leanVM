module

public import ProverAsm.Runtime.ClaimDrains
public import ProverX64V3Clmul.Trace.Append.Seg
public import ProverX64V3Clmul.Trace.Append.CallPre
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Trace.Append.Tasks
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Runtime.ThereOf

/-!
# The call's stack at a dispatch of `RowSet::append` (x86-64)

- `stack_since`: a byte of the call's stack is still data memory at the dispatch, and none of the runtime's.
- `slotsOk_since`: `slotsOk_of_since` for a call that may have given a block back.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Kraken.Labels]

end

end

public section

/-! ## The way to a cut of the tasks' loop -/

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

end

/-! ## From the way to the dispatch -/

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {T : Nat} {σ0 σ : RtState} {pool wp cell : BitVec 64}
  {sc : ProverAsm.Statement.Commit.X64.Scratches} {rs : List (BitVec 64 × Nat)} {m md : MachineData} {job : Job}
  {lines : Nat → BitVec 64 × Nat} {slot priv : BitVec 64 → Prop}

/-- **A byte of the call's stack at the dispatch**: still data memory, and none of the runtime's or a scratch's. -/
theorem stack_since {vt : BitVec 64} (E : EntryOk rt S σ0 T pool wp cell sc rs vt m)
    (L : CallSince T pool wp rs σ0 sc.lines m.dmem σ lines md.dmem) {q : BitVec 64} (hr : scratchRet m S q) :
    (md.dmem.get? q).isSome ∧ OffRt σ T sc.tbs sc.off lines q := by
  obtain ⟨hsS, -, -, hso, -, hgo⟩ := E.rt
  have hm := BarFix.mapped hsS.2.2 hr
  have hR : ∀ w < T, ∀ q, InScratch (scratchCell (sc.tbs w) sc.off) (sc.lines w) q →
      ProverAsm.Statement.Commit.X64.InRegions (sc.regions T) q :=
    fun w hw q hq ↦ hq.elim (fun hq ↦ ⟨_, List.mem_flatMap.2 ⟨w, List.mem_range.2 hw, List.mem_cons_self⟩, hq⟩)
      fun hq ↦ ⟨_, List.mem_flatMap.2 ⟨w, List.mem_range.2 hw, List.mem_cons_of_mem _ List.mem_cons_self⟩, hq⟩
  have hl : ¬ Loose σ0 T sc.lines rs m.dmem q := by
    rintro ((h | h | ⟨w, hw, h⟩) | h)
    · exact hso q hr h
    · rw [← Option.not_isSome, hm] at h; cases h
    · exact E.scr q (hR w hw q (.inr h)) hr
    · exact (E.given q h).1 hr
  refine ⟨L.kept q hl hm, fun h ↦ hl (L.own q h), fun l hsym i hi h ↦ ?_, fun w hw h ↦ h.elim (fun h ↦ E.scr q
      (hR w hw q (.inl h)) hr)
    fun h ↦ hl (L.lines w hw q h)⟩
  obtain rfl := BarFix.one h
  exact hgo l hsym i hi hr

/-- `slotsOk_of_since` for a call that may have given a block back: `free` and `realloc` may unmap it, so not all of
the
entry's memory is mapped at the dispatch, but the call's stack is. -/
theorem slotsOk_since (hT2 : 2 ≤ T) (E : EntryOk rt S σ0 T pool wp cell sc rs job.vtable m)
    (L : CallSince T pool wp rs σ0 sc.lines m.dmem σ lines md.dmem) (A : SiteOn m md S S' pool slot priv) {c0 : Nat}
    {stk : Nat → BitVec 64} {mem : DataMem} {stop : MachineState → Prop} :
    (dispOf rt S' T sc.tbs sc.off job cell σ lines c0 md slot priv stop stk mem).SlotsOk := by
  have hsh := E.shared.2.2.2.1
  intro q hq
  obtain ⟨hr, hn⟩ := A.slot q hq
  obtain ⟨hm, ho⟩ := stack_since E L hr
  have hpb : ¬ PoolBytes σ0 T pool wp cell sc.tbs m.dmem q := fun h ↦ (hsh q h).1 hr
  obtain ⟨h1, h2⟩ := free_byte (S' := S') (c0 := c0) (stk := stk) (mem := mem) (slot := slot) (priv := fun _ ↦ False)
      (stop := stop)
    hT2 E L A.rdi hpb ho.2.1 not_false
  refine ⟨hm, hn, h2, fun h ↦ h1 (.inl h), ho, ?_, fun h ↦ (E.vt q h).2.2.1 hr, fun h ↦ hpb (.inl (.inr (.inr (.inr
      (.inr h))))),
    fun h ↦ (E.shared.2.2.2.2.1 hT2 q h).1 hr⟩
  rintro (h | h | h)
  · exact hpb (.inl (.inr (.inl h)))
  · exact hpb (.inl (.inr (.inr (.inl h))))
  · exact hpb (.inl (.inr (.inr (.inr (.inl h)))))

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m md : MachineData} {tb : Tbl} {data : BitVec 64} {n : Nat}
  {σ : RtState} {lines : Nat → BitVec 64 × Nat} {o : MachineState} {slot priv : BitVec 64 → Prop} {out : Int64}
  {J I stop : MachineState → Prop}

end

end

#guard_axioms slotsOk_since

end ProverX64V3Clmul.Trace.Append.Body
