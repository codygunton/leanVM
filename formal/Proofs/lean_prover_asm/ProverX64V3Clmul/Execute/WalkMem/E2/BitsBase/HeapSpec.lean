module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
public import ProverX64V3Clmul.Execute.WalkMem.HintEntry

/-!
# `heap_base::<Mem>` as a call on the `Mem` (x86-64)

`bits_base`'s heap run (`execute.rs:748`) calls `heap_base::<Mem>(out, m, cell, what)`
(`execute.rs:726`, `.LBB484_1734`'s call at `1742` in `walk::<Mem>`): RDI the
`Result<u32, Fault>`'s 48 bytes (a frame slot), RSI the `Mem`, EDX the cell, RCX:R8 `what`.
`MemHeapBaseSpec` states it by the `Mem`'s call contracts (and `Cell::UNWRITTEN`'s copy,
`UnwrittenOk`) (`WalkMem/Callees.lean`): from
`MemCallPre` and the result's slot (`OutArgs`), `MemCallPost` into the model's `heapBase`'s `Mem`,
the result `Ok k` (the niche `-1` at `0`, `k` at `4`) or an error's tag (`u32` at `0`, neither
`Stop`'s `5` nor the niche). `HeapBase.lean`'s `HeapFullSpec` is the function's own contract.

`On.outArgs` and `On.unwrittenOk` give them for a frame slot from the loop's state.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase

open ProverX64V3Clmul.Runtime (SpecOrAbort)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (OutOk u32Arg)
open ProverX64V3Clmul.Hints (GPowHdr OffTable)
open ProverAsm.Model.Execute (Mem heapBase inK)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- `heap_base::<Mem>`'s symbol. -/
def heapBaseLabel : Label :=
  "_RINvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute9heap_baseNtB2_3MemEB6_"

/-- The `Mem` after `heap_base` on cell `c`: the g-power table `GPow::log`'s on a word in `K`, else
unchanged (`HeapBase.heapG`). -/
def heapMem (x : Mem GPow) (c : Nat) : Mem GPow :=
  { x with g := match inK (x.word c) with
    | .ok y => (x.g.log y).2
    | .error _ => x.g }

/-- **A call's result slot** `out` of `n` bytes, the `Mem` `x` at `ma`: `OutOk` (data memory, not
wrapping, none the runtime's or a GOT slot, apart from the call's stack), apart from the `Mem`'s
regions, from `TABLE` and its blocks and from the links' static empty group. -/
def OutArgs [Kraken.Labels] (σ : RtState) (S : Nat) (ma : BitVec 64) (hm : MemHdrs) (x : Mem GPow)
    (tb : Option GPowHdr) (out : BitVec 64) (n : Nat) (m : MachineData) : Prop :=
  OutOk σ m S out n ∧ (∀ r ∈ memRegions ma hm x, Apart out n r.1 r.2) ∧ OffTable tb [(out, n)] ∧
    (hm.t.mask = 0 → Apart hm.ctrl 16 out n)

/-- **`Cell::UNWRITTEN`'s copy** (`zeroWordLabel`, the `24` bytes `heap_base` reads past `used`):
not wrapping, apart from the call's stack and the result's `48` bytes at RDI, its three words
zero. -/
def UnwrittenOk [Kraken.Labels] (S : Nat) (m : MachineData) : Prop :=
  NoWrap (addrOf zeroWordLabel) 24 ∧
    Apart (addrOf zeroWordLabel) 24 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
    Apart (addrOf zeroWordLabel) 24 (reg m .rdi) 48 ∧
    ∀ i < 3, WordAt m.dmem (addrOf zeroWordLabel + BitVec.ofNat 64 (8 * i)) 8 0

/-- **`heap_base::<Mem>(out, self, cell, what)`** (RDI, RSI, EDX, RCX:R8): the model's
`heapBase` of the cell. `Ok (k, x')`: the `Mem` `x'`, at `out` the niche `-1` (`u32`) and `k` at
`4`; an error: the `Mem` `heapMem`, at `out` the fault's tag (`u32`, `faultTag`), neither `Stop`'s
`5` nor the niche. Only the result's 48 bytes are written in the frame. -/
def MemHeapBaseSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb, SpecOrAbort (Kraken.label! heapBaseLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rsi) hm x tb m ∧
      OutArgs σ S (reg m .rsi) hm x tb (reg m .rdi) 48 m ∧ UnwrittenOk S m)
    (fun m m' ↦ let out := reg m .rdi
      match heapBase x (u32Arg m .rdx) with
      | .ok (k, x') => MemCallPost rt S σ (reg m .rsi) hm x tb x' (InRange out 48) []
          (fun _ m' ↦ WordAt m'.dmem out 4 (2 ^ 32 - 1) ∧ WordAt m'.dmem (out + 4#64) 4 k) m m'
      | .error e => MemCallPost rt S σ (reg m .rsi) hm x tb (heapMem x (u32Arg m .rdx))
          (InRange out 48) [] (fun _ m' ↦ ∃ ft, WordAt m'.dmem out 4 ft ∧ ft ≠ 5 ∧
            ft ≠ 2 ^ 32 - 1 ∧ ft = SegWalk.faultTag e) m m')

end

section
variable [Host] {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- **A frame slot as a call's result** (`OutArgs`): from the loop's state at `m0`, at the call's
entry `m` (RSP `R - 8`), the handler having spilled frame bytes `W0` off what `Held` reads. -/
public theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.outArgs {m0 : MachineData} (h : On c s L m0) (hrsp : rspOf m = c.R - 8#64)
    (hk0 : Kept m0.dmem m.dmem) {W0 : BitVec 64 → Prop} (hs0 : SameOutside m0.dmem m.dmem W0)
    (hW0 : ∀ p, W0 p → ¬ HeldReads c s p) {o n : Nat} (hle : o + 8 + n ≤ frameBytes)
    (hn : 0 < n) : OutArgs s.σ c.S c.ma s.hm s.mem s.tb (c.slot o) n m := by
  have H := h.held
  have H1 : Held c s m.dmem := H.of_agree hk0 fun p hp ↦ hs0 p fun hw ↦ hW0 p hw hp
  have hnw := h.frame_noWrap
  have hFr : c.frameReg ∈ s.regions c := List.mem_append_left _ (by simp [Ctx.fixedRegs])
  have hFo : c.frameReg ∈ others c s := by simp [others]
  have hsl : c.slot o = c.R - 8#64 + BitVec.ofNat 64 (o + 8) := by simpa using c.slot_add o 0
  have subAp : ∀ {a : BitVec 64} {k : Nat}, Apart (c.R - 8#64) frameBytes a k →
      Apart (c.slot o) n a k := fun hap' ↦ by rw [hsl]; exact E3.sub_apart hnw (by omega) hn hap'
  have hsym : ∀ {a b : Region}, Apart a.1 a.2 b.1 b.2 → Apart b.1 b.2 a.1 a.2 := fun h ↦ h.symm
  obtain ⟨-, -, hcross⟩ :=
    List.pairwise_append.1 (((regions_perm c s).pairwise_iff hsym).1 H.disj.2)
  refine ⟨h.slotOut hrsp hk0 hle hn, fun r hr ↦ subAp (hcross _ hFo _ hr), fun r hr ↦ ?_,
    fun hm0 ↦ ?_⟩
  · simp only [List.mem_singleton] at hr
    subst hr
    obtain ⟨hT, hTb⟩ := H.offTable _ hFr
    exact ⟨subAp hT, fun hb htb b hb' ↦ subAp (hTb hb htb b hb')⟩
  · have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmask := H1.mem.mem.links.hdr.mask
    rw [e, hm0] at hmask
    obtain ⟨-, -, -, -, hapE⟩ := H1.empty.1 s.hm.ctrl H1.mem.mem.links.hdr.ptr hmask
    exact (subAp (hapE _ hFr).symm).symm

/-- **`Cell::UNWRITTEN`'s copy at a call** (`UnwrittenOk`): from the loop's state at `m0`, at the
call's entry `m` (RSP `R - 8`, memory kept but frame bytes `W0` off what `Held` reads), the result
a frame slot. -/
public theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.unwrittenOk {m0 : MachineData}
    (h : On c s L m0) (hrsp : rspOf m = c.R - 8#64) (hk0 : Kept m0.dmem m.dmem)
    {W0 : BitVec 64 → Prop} (hs0 : SameOutside m0.dmem m.dmem W0)
    (hW0 : ∀ p, W0 p → ¬ HeldReads c s p) {o : Nat} (hle : o + 8 + 48 ≤ frameBytes)
    (hrdi : reg m .rdi = c.slot o) : UnwrittenOk c.S m := by
  have H := h.held
  have H1 : Held c s m.dmem := H.of_agree hk0 fun p hp ↦ hs0 p fun hw ↦ hW0 p hw hp
  have hnw := h.frame_noWrap
  have hq := zeroWord_mem_roData
  have hFr : c.frameReg ∈ s.regions c := List.mem_append_left _ (by simp [Ctx.fixedRegs])
  have e8 : rspOf m - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) := by
    rw [hrsp, BitVec.ofNat_add]; abel
  have hsl : c.slot o = c.R - 8#64 + BitVec.ofNat 64 (o + 8) := by simpa using c.slot_add o 0
  refine ⟨(H.roOk _ hq).2.1, by rw [e8]; exact H.stack.2.2 _ hq, ?_, H1.wconsts.2.2.2.2.1.2.2.1⟩
  rw [hrdi, hsl]
  exact (E3.sub_apart hnw (by omega) (by decide) (H.ro _ hFr _ hq)).symm

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase
