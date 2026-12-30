module

public import ProverAsm.Contract.Prove.HoldReturn
public import ProverAsm.Contract.Prove.HeapLeft
public import ProverX64V3Clmul.Execute.ExecOnce.LaterCall
public import ProverX64V3Clmul.Execute.ExecOnce.ExecAtCpu
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePackets
public import ProverX64V3Clmul.Runtime.SetupStopIn
public import ProverAsm.Contract.Prove.CallerPlaces
public import ProverAsm.Contract.Prove.ProveToOod
public import ProverAsm.Contract.Prove.PublishCaller
public import ProverX64V3Clmul.Shim.StartK.OrStop
import all ProverAsm.Contract.Prove.FirstCall
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Shim.Drop.Prog.To
import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Heavy

/-!
# A call of `leanvm_prover_prove` after one that returned an error of the input (x86-64)

A call that ends before `cpu::prove` is walked in full: `start` refused the input, or the rate or the buffer is bad. So what it leaves is known, and the next call is legal with no open part on
the state:

- `ReturnKept.state`: `KeptState` at the return, for the memory of the call's start with the buffers of `TABLES`;
- `CallerKeeps`, **`KeptState.keep`**: the caller's own steps between two calls, which leave the bytes that the process keeps alone, keep it. It holds for any call. `KeptState.here`,
  `CallerKeeps.free`, `CallerKeeps.malloc`, `CallerKeeps.write`: a caller that frees blocks of its own, allocates and writes its own memory is such, by the contracts of the C library;
- `CallerInput`: what the caller gives of the next call. The state of the runtime is not in it: `CallerKeeps` has that;
- **`prove_error_leaks_nothing`**: the same path, and at the error return the live blocks are those of the call and what the process builds once (`OnlyTables`). `CallerKeeps.tables`: the caller's
  steps leave `TABLES` built or not built;
- **`prove_after_error`**: from a legal call to `cpu::prove`'s call, or to an allocation failure, or to an error return after which each call is legal whose caller gives its own part.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Layout (TablesBuilt)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem)
open ProverX64V3Clmul.DispKit (Runs RunsBy eventually_runsBy)
open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc keysCell startWrites)

@[expose] public section

/-- **The caller's own steps from a return `m` of Prove**, with the runtime at `σ`, to the next call's entry `m'`, at `σ'`:

- `quiet`: the bytes that the process keeps (`KeptByte`) and the executor's read-only objects stay as they are, each live block with one of them stays live and no new block has one, and the
  runtime takes none of them;
- `hole`: the hole is unmapped;
- `rt`: the runtime is at `σ'`.

What else the caller writes, allocates or frees is its own. The kept bytes include the writable statics, among them std's `KEYS`, and the dispatcher's thread-locals. So these callers are not
covered: one that shares this copy of std and changes its statics between the calls (it makes a `RandomState`, or starts a thread with it), and one from which a signal handler enters the prover.
With the pool set up, `σ` and `σ'` are states outside a dispatch: what a worker writes on its way to sleep after its last job is a kept byte, so it is before `m`, or `same` does not hold.
`quiet` names the same blocks of thread-local storage and the same records in `σ` and `σ'`; that the caller is the same thread is said where `tb` is tied to it, by `__tls_get_addr`'s contract. -/
structure CallerKeeps [Host] (rt : Runtime) (σ : RtState) (tb : BitVec 64) (M : BitVec 64 → Prop) (t : Option GPowHdr) (m : MachineData) (σ' : RtState) (m' : MachineData) : Prop where
  quiet : Quiet σ σ' m.dmem m'.dmem fun q ↦ KeptByte σ tb M t q ∨ InRegions execOnly.readOnly q
  hole : HoleUnmapped m'.dmem
  rt : RtAt rt σ' m'.dmem

/-- **What the caller gives of a new call**: `ProveInput` without the state of the runtime and the hole, which `CallerKeeps` has. `stack`, `stackOwn`, `stackGot`: the call's stack is there, off
the runtime's memory and its GOT slots. The other fields are those of `ProveInput`. -/
structure CallerInput [Host] (b : ProverX64V3Clmul.Shim.Ctx) (x : ProverAsm.Statement.Input) (R : BitVec 64 → Prop) : Prop where
  input : ProverAsm.Statement.InputAt R b.m0.dmem b.inp x
  output : ProverAsm.Statement.OutputAt b.m0.dmem b.outp b.buf b.cap 1
  align : (rspOf b.m0).toNat % 16 = 8
  df : b.m0.df = false
  stack : StackOk b.m0 (ProverX64V3Clmul.Shim.frameSize + b.S)
  stackOwn : ∀ p, scratchRet b.m0 (ProverX64V3Clmul.Shim.frameSize + b.S) p → ¬ b.σ₀.own p
  stackGot : GotOffStack b.m0 (ProverX64V3Clmul.Shim.frameSize + b.S)
  areas : ∀ p, R p → ¬ InRange b.outp 32 p ∧ ¬ InRange b.buf b.cap p ∧ ¬ scratchRet b.m0 (ProverX64V3Clmul.Shim.frameSize + b.S) p ∧ ¬ b.σ₀.own p
  out : ∀ p, InRange b.outp 32 p → ¬ InRange b.buf b.cap p ∧ ¬ scratchRet b.m0 (ProverX64V3Clmul.Shim.frameSize + b.S) p ∧ ¬ b.σ₀.own p
  buf : ∀ p, InRange b.buf b.cap p → ¬ scratchRet b.m0 (ProverX64V3Clmul.Shim.frameSize + b.S) p ∧ ¬ b.σ₀.own p
  outWrap : NoWrap b.outp 32
  empty : b.cap = 0 → ∀ o ∈ (b.hjt, 64) :: b.objs, Apart o.1 o.2 b.buf 0
  got : ∀ p, R p ∨ InRange b.outp 32 p ∨ InRange b.buf b.cap p → GotApart p 1
  live : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + ProverX64V3Clmul.Shim.frameSize + 8)

/-- **`cpu::prove`'s entry in Prove's call**, for any rate: the state `st` is that entry on a program that `start` made, with what the call has there (`AtProve`), the executor's image
(`ExecLoaded`) and `TABLES` built, and `PublishStart` if the rate is one of the four. Prove checks only that the rate is a `u32` and the buffer is there (`ArgsOk`), so its run gets here also with
another rate, such as `9`: `cpu::prove` refuses that one. -/
def CallsCpuProve [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (st : MachineState) : Prop :=
  st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ArgsOk b x ∧ ∃ σ program bl, AtProve b tb cell off Hm x σ program bl st.data ∧
    ExecLoaded (fun p ↦ callMine b.S st.data p ∨ HeldMem σ (Hm st.data.dmem) p) σ st.data tb off ∧ TablesBuilt st.data.dmem ∧
    (1 ≤ x.rho ∧ x.rho ≤ 4 → PublishStart b.rt tb off b.S x program bl x.rho σ (Hm st.data.dmem) st.data)

end

public section

/-- A step that leaves `H` alone leaves each part of it alone. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.Quiet.part {σ σ' : RtState} {H H' : BitVec 64 → Prop} {d d' : DataMem} (h : Quiet σ σ' d d' H) (hs : ∀ q, H' q → H q) : Quiet σ σ' d d' H' where
  threads := h.threads
  live := h.live
  same q hq := h.same q (hs q hq)
  own q hq := h.own q (hs q hq)
  keep c hc := fun ⟨q, hq, hx⟩ ↦ h.keep c hc ⟨q, hs q hq, hx⟩
  new c hc := (h.new c hc).imp_right fun hn ⟨q, hq, hx⟩ ↦ hn ⟨q, hs q hq, hx⟩

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M X : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat} {t : Option GPowHdr} {σ σ' : RtState}
  {m m' : MachineData}

/-- With a good rate, it is the entry from which the published run goes on (`AtCpuProve`). -/
theorem CallsCpuProve.published {Hm : DataMem → BitVec 64 → Prop} {st : MachineState} (h : CallsCpuProve b tb cell off Hm x st) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) : AtCpuProve b tb cell off Hm x st :=
  let ⟨h0, _, σ, program, bl, h1, h2, h3, h4⟩ := h
  ⟨h0, σ, program, bl, h1, h4 hρ, h2, h3⟩

/-- **`ProveInput` from the caller's part and the runtime's state.** -/
theorem CallerInput.toProve (C : CallerInput b x R) (hr : RtAt b.rt b.σ₀ b.m0.dmem) (hh : HoleUnmapped b.m0.dmem) : ProveInput b x R where
  input := C.input
  output := C.output
  align := C.align
  df := C.df
  rt := ⟨C.stack, hr.1, hr.2.1, C.stackOwn, hr.2.2, C.stackGot⟩
  hole := hh
  areas := C.areas
  out := C.out
  buf := C.buf
  outWrap := C.outWrap
  empty := C.empty
  got := C.got
  live := C.live

/-- **A kept byte is data memory, and none of the runtime's.** -/
theorem KeptState.kept (h : KeptState σ tb off M t m) (hla : LiveApart σ m.dmem) {q : BitVec 64} (hq : KeptByte σ tb M t q ∨ InRegions execOnly.readOnly q) :
    (m.dmem.get? q).isSome ∧ ¬ σ.own q := by
  have block : ∀ {c : BitVec 64 × Nat}, c ∈ σ.live → InRange c.1 c.2 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun hc hx ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hx
    exact ⟨(hla.2.2 _ hc).1 i hi, hla.1 _ hc i hi⟩
  have img : InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb) q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun ⟨r, hr, hx⟩ ↦
    ⟨BarFix.mapped (h.image r hr).1 hx, ((h.image r hr).2 q hx).1⟩
  rcases hq with (((hq | hq) | ⟨c, hc, -, hx⟩) | hq) | hq
  · exact ⟨h.map q hq, (h.safe q hq).1⟩
  · exact (table_facts (tb := tb) h.table hq).elim (fun ⟨r, hr, hx⟩ ↦ img ⟨r, by simp only [List.mem_append] at hr ⊢; tauto, hx⟩) fun ⟨c, hc, hx⟩ ↦ block hc hx
  · exact block hc hx
  · exact img hq
  · have hn := fun hs ↦ h.objects.2 q hs hq
    exact ⟨Option.isSome_iff_ne_none.2 fun e ↦ hn (.inr (.inl (Option.isNone_iff_eq_none.2 e))), fun ho ↦ hn (.inl ho)⟩

section
variable {rt : Runtime} {σ1 σ2 : RtState} {m1 m2 : MachineData} {S n : Nat}

/-- **At the return itself**, before any step of the caller's. -/
theorem KeptState.here (h : KeptState σ tb off M t m) (hr : RtAt rt σ m.dmem) : CallerKeeps rt σ tb M t m σ m :=
  ⟨⟨⟨rfl, rfl⟩, hr.2.1, fun _ _ ↦ rfl, fun _ hq ↦ (h.kept hr.2.1 hq).2, fun _ hc _ ↦ hc, fun _ hc ↦ .inl hc⟩, h.hole, hr⟩

/-- **A call of the C library by the caller**, from `m1` to `m2`: its stack and what it is given have no kept byte, it keeps the blocks that have one, and its new blocks have none. -/
theorem CallerKeeps.call (k : CallerKeeps rt σ tb M t m σ1 m1) (h : KeptState σ tb off M t m) (hla : LiveApart σ m.dmem) {G Rel : BitVec 64 → Prop} (hp : RtPostRel rt S σ1 σ2 G Rel m1 m2)
    (hh : HoleKept m1 m2) (hs : ∀ q, KeptByte σ tb M t q ∨ InRegions execOnly.readOnly q → ¬ scratch m1 S q ∧ ¬ G q)
    (keep : ∀ c ∈ σ1.live, Meets (fun q ↦ KeptByte σ tb M t q ∨ InRegions execOnly.readOnly q) c → c ∈ σ2.live)
    (new : ∀ c ∈ σ2.live, c ∈ σ1.live ∨ ¬ Meets (fun q ↦ KeptByte σ tb M t q ∨ InRegions execOnly.readOnly q) c) : CallerKeeps rt σ tb M t m σ2 m2 := by
  obtain ⟨-, i, l, s, o, g, th⟩ := hp
  have Q := k.quiet
  have map : ∀ q, KeptByte σ tb M t q ∨ InRegions execOnly.readOnly q → ¬ (m1.dmem.get? q).isNone := fun q hq hn ↦ by
    rw [Q.same q hq] at hn
    exact isNone_not_some hn (h.kept hla hq).1
  exact {
    quiet := {
      threads := ⟨th.1.trans Q.threads.1, th.2.trans Q.threads.2⟩
      live := l
      same := fun q hq ↦ (s q fun hx ↦ hx.elim (Q.own q hq) fun hx ↦ hx.elim (hs q hq).1 fun hx ↦ hx.elim (hs q hq).2 (map q hq)).trans (Q.same q hq)
      own := fun q hq ho ↦ (o q ho).elim (Q.own q hq) fun hx ↦ hx.elim (map q hq) (hs q hq).2
      keep := fun c hc hm ↦ keep c (Q.keep c hc hm) hm
      new := fun c hc ↦ (new c hc).elim (Q.new c) .inr }
    hole := fun p hp ↦ hh p hp (k.hole p hp)
    rt := ⟨i, l, g⟩ }

/-- The caller's steps leave `TABLES`' 56 bytes, so its list of buffers. -/
theorem CallerKeeps.tables (k : CallerKeeps rt σ tb M t m σ1 m1) : gPowBlocks m1.dmem = gPowBlocks m.dmem :=
  gPowBlocks_same fun _ hi ↦ k.quiet.same _ (.inl (.inr (by
    obtain ⟨r, hm, hx⟩ := stat_image (written_stat (tb := tb) (tables_written hi))
    exact ⟨r, by simp only [List.mem_append] at hm ⊢; tauto, hx⟩)))

/-- **The caller frees a block of its own**, one with no kept byte, or the null pointer: what `free`'s contract says of the call from `m1` to `m2`. Its other blocks stay live. -/
theorem CallerKeeps.free (k : CallerKeeps rt σ tb M t m σ1 m1) (h : KeptState σ tb off M t m) (hla : LiveApart σ m.dmem) (hp : FreePost rt S σ1 n m1 m2)
    (hs : ∀ q, KeptByte σ tb M t q ∨ InRegions execOnly.readOnly q → ¬ scratch m1 S q)
    (hf : ∀ q, KeptByte σ tb M t q ∨ InRegions execOnly.readOnly q → ¬ InRange (reg m1 .rdi) n q) :
    ∃ σ2, CallerKeeps rt σ tb M t m σ2 m2 ∧ ∀ c ∈ σ1.live, c ≠ (reg m1 .rdi, n) → c ∈ σ2.live := by
  obtain ⟨σ2, ⟨-, hp, hl⟩ | ⟨-, hp, hl⟩, hh⟩ := hp
  · exact ⟨σ2, k.call h hla hp hh (fun q hq ↦ ⟨hs q hq, id⟩) (fun c hc _ ↦ hl ▸ hc) fun c hc ↦ .inl (hl ▸ hc), fun c hc _ ↦ hl ▸ hc⟩
  · have keep : ∀ c ∈ σ1.live, c ≠ (reg m1 .rdi, n) → c ∈ σ2.live := fun c hc hne ↦ by
      rw [hl]
      exact (List.mem_erase_of_ne hne).2 hc
    refine ⟨σ2, k.call h hla hp hh (fun q hq ↦ ⟨hs q hq, hf q hq⟩) (fun c hc ⟨q, hq, hx⟩ ↦ keep c hc fun e ↦ ?_) fun c hc ↦ .inl (List.mem_of_mem_erase (hl ▸ hc)), keep⟩
    subst e
    exact hf q hq hx

/-- **The caller allocates**: what `malloc`'s contract says of the call from `m1` to `m2`. The new block has no kept byte: its bytes were the runtime's or unmapped. -/
theorem CallerKeeps.malloc (k : CallerKeeps rt σ tb M t m σ1 m1) (h : KeptState σ tb off M t m) (hla : LiveApart σ m.dmem) {p : BitVec 64} {al : BitVec 64 → Prop}
    (hp : Allocated rt S σ1 σ2 m1 m2 p n al) (hs : ∀ q, KeptByte σ tb M t q ∨ InRegions execOnly.readOnly q → ¬ scratch m1 S q) : CallerKeeps rt σ tb M t m σ2 m2 := by
  obtain ⟨hp, ha, hh⟩ := hp
  refine k.call h hla hp hh (fun q hq ↦ ⟨hs q hq, id⟩) (fun c hc _ ↦ ?_) fun c hc ↦ ?_
  · rcases ha with ⟨-, hl⟩ | ⟨-, -, -, hl⟩
    · exact hl ▸ hc
    · exact hl ▸ List.mem_cons_of_mem _ hc
  · rcases ha with ⟨-, hl⟩ | ⟨-, hb, -, hl⟩
    · exact .inl (hl ▸ hc)
    · rw [hl] at hc
      refine (List.mem_cons.1 hc).symm.imp_right fun e ⟨q, hq, hx⟩ ↦ ?_
      subst e
      obtain ⟨i, hi, rfl⟩ := range_offset hx
      rcases (hb.2.2 i hi).1 with ho | hn | hf
      · exact k.quiet.own _ hq ho
      · rw [k.quiet.same _ hq] at hn
        exact isNone_not_some hn (h.kept hla hq).1
      · exact hf

/-- **The caller writes memory of its own**: the bytes `W`, none of them kept, the runtime's or a GOT slot's, and unmaps nothing. -/
theorem CallerKeeps.write (k : CallerKeeps rt σ tb M t m σ1 m1) {W : BitVec 64 → Prop} (hw : SameOutside m1.dmem m2.dmem W) (hm : KeptOff (fun _ ↦ False) m1.dmem m2.dmem) (hh : HoleKept m1 m2)
    (hW : ∀ q, W q → ¬ (KeptByte σ tb M t q ∨ InRegions execOnly.readOnly q) ∧ ¬ σ1.own q ∧ GotApart q 1) : CallerKeeps rt σ tb M t m σ1 m2 := by
  obtain ⟨i, l, g⟩ := k.rt
  have l' : LiveApart σ1 m2.dmem := ⟨l.1, l.2.1, fun c hc ↦ ⟨fun j hj ↦ hm _ id ((l.2.2 c hc).1 j hj), (l.2.2 c hc).2⟩⟩
  exact {
    quiet := { k.quiet with
      live := l'
      same := fun q hq ↦ (hw q fun hx ↦ (hW q hx).1 hq).trans (k.quiet.same q hq) }
    hole := fun p hp ↦ hh p hp (k.hole p hp)
    rt := ⟨rt.inv_frame σ1 _ _ i fun p hp ↦ hw p fun hx ↦ (hW p hx).2.1 hp, l', fun s hs ↦
      ⟨(g.1 s hs).1.of_agree fun j hj ↦ hw _ fun hx ↦ (hW _ hx).2.2 s hs j hj (by unfold InRange; simp), (g.1 s hs).2⟩, g.2⟩ }

end

/-- **The caller's own steps keep `KeptState`**, with `TABLE`'s bytes the same ones. `hla`, `hg`: the live blocks and the GOT slots at the return. -/
theorem KeptState.keep {rt : Runtime} (h : KeptState σ tb off M t m) (hla : LiveApart σ m.dmem) (hg : GotSlots σ m.dmem) (k : CallerKeeps rt σ tb M t m σ' m') :
    ∃ t', KeptState σ' tb off M t' m' ∧ ∀ q, KeptByte σ' tb M t' q → KeptByte σ tb M t q := by
  have Q := k.quiet
  have img : ∀ {q}, InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb) q → KeptByte σ tb M t q ∨ InRegions execOnly.readOnly q := fun hq ↦ .inl (.inr hq)
  have stat : ∀ {q}, StatByte tb q → InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb) q := fun hq ↦
    let ⟨r, hm, hx⟩ := stat_image hq
    ⟨r, by simp only [List.mem_append] at hm ⊢; tauto, hx⟩
  have mem : ∀ {q}, M q ∨ TableMem t q → KeptByte σ tb M t q ∨ InRegions execOnly.readOnly q := fun hq ↦ .inl (.inl (.inl hq))
  obtain ⟨t', ht, hte, -⟩ := table_of_quiet h.table (fun p hp ↦ by
    rcases hp with hp | ⟨g, rfl, c, hc, hp⟩
    · obtain ⟨h1, -, h3, h4, -⟩ := id h.table
      refine ⟨BarFix.mapped h1 hp, h3 p ⟨_, List.mem_singleton_self _, hp⟩, fun l hl i hi hin ↦ h4 l hl i hi ?_⟩
      rwa [← BarFix.one hin] at hp
    · obtain ⟨-, -, -, -, -, hT⟩ := id h.table
      have hl := (hT.2.2.1 c hc).1
      obtain ⟨i, hi, rfl⟩ := range_offset hp
      refine ⟨(hla.2.2 c hl).1 i hi, hla.1 c hl i hi, fun l hl' j hj hin ↦ hg.2.1 c hl l hl' j hj ?_⟩
      rwa [← BarFix.one hin] at hp) (Q.part fun _ hq ↦ mem (.inr hq))
  have fix : ∀ r ∈ proveImageAll.fixed, ∀ q, InRange r.1 r.2 q → m'.dmem.get? q = m.dmem.get? q := fun r hr q hq ↦
    Q.same q (img ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hq⟩)
  refine ⟨t', {
    ready := h.ready.step (Q.part fun _ hq ↦ hq.elim (fun hq ↦ mem (.inl hq)) fun hq ↦ img (stat hq)) (fun _ ↦ Iff.rfl) rfl
    safe := fun p hp ↦ ⟨Q.own p (mem (.inl hp)), (h.safe p hp).2⟩
    map := fun p hp ↦ by
      rw [Q.same p (mem (.inl hp))]
      exact h.map p hp
    image := fun r hr ↦ ⟨fun i hi ↦ by
      rw [Q.same _ (img ⟨r, hr, inRange_offset hi⟩)]
      exact (h.image r hr).1 i hi, fun q hq ↦ ⟨Q.own q (img ⟨r, hr, hq⟩), fun c hc hx ↦
        (Q.new c hc).elim (fun hc ↦ ((h.image r hr).2 q hq).2 c hc hx) fun hn ↦ hn ⟨q, img ⟨r, hr, hq⟩, hx⟩⟩⟩
    hole := k.hole
    file := h.file.of_same fix
    loader := h.loader.of_same fix
    execFile := h.execFile.of_same fun r hr q hq ↦ Q.same q (.inr ⟨r, by
      simpa only [Image.fixed, Image.loaderWords, execOnly_objects.got, execOnly_objects.weak, execOnly_objects.tls, List.map_nil, List.append_nil] using hr, hq⟩)
    table := ht
    tableApart := fun p hp hx ↦ h.tableApart p hp ((hte p).1 hx)
    keys := h.keys
    objects := ⟨h.objects.1, fun q hq hx ↦ ?_⟩ }, fun q hq ↦ ?_⟩
  · have old := fun hs ↦ h.objects.2 q hs hx
    rcases hq with hq | hq | ⟨c, hc, hin⟩
    · exact Q.own q (.inr hx) hq
    · rw [Q.same q (.inr hx)] at hq
      exact old (.inr (.inl hq))
    · exact (Q.new c hc).elim (fun hc ↦ old (.inr (.inr ⟨c, hc, hin⟩))) fun hn ↦ hn ⟨q, .inr hx, hin⟩
  · have hb : ∀ {p}, M p ∨ TableMem t' p → M p ∨ TableMem t p := fun hp ↦ hp.imp_right (hte _).1
    rcases hq with (hq | ⟨c, hc, ⟨p, hp, hin⟩, hx⟩) | hq
    · exact .inl (.inl (hb hq))
    · exact .inl (.inr ⟨c, (Q.new c hc).resolve_right fun hn ↦ hn ⟨p, mem (hb hp), hin⟩, ⟨p, hb hp, hin⟩, hx⟩)
    · exact .inr hq

/-- **`KeptState` at a return before `cpu::prove`'s call**, from `ReturnKept` for the executor's read-only objects. `I`, `hx`, `hMx`: the call's own premises. -/
theorem _root_.ProverAsm.Contract.Prove.ReturnKept.state {t' : Option GPowHdr} (h : ReturnKept b tb cell off R M (InRegions execOnly.readOnly) t' σ m) (I : LegalCall b x R tb cell off M t)
    (hx : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) :
    KeptState σ tb off (withTables M m.dmem) t' m := by
  obtain rfl := I.cellEq
  have live : ∀ {q}, InRegions (gPowBlocks m.dmem) q → ∃ c ∈ σ.live, InRange c.1 c.2 q := fun ⟨c, hc, hq⟩ ↦ ⟨c, gPow_live h.ready.tables hc, hq⟩
  exact {
    ready := h.ready.toReadyState
    safe := h.safe
    map := h.mapped
    image := h.image
    hole := h.hole
    file := I.image.file.of_same fun r hr q hq ↦ h.fixed q ⟨r, hr, hq⟩
    loader := I.image.loader.of_same fun r hr q hq ↦ h.fixed q ⟨r, hr, hq⟩
    execFile := hx.file.of_same fun r hr q hq ↦ (h.extra q ⟨r, by
      simpa only [Image.fixed, Image.loaderWords, execOnly_objects.got, execOnly_objects.weak, execOnly_objects.tls, List.map_nil, List.append_nil] using hr, hq⟩).1
    table := h.ready.table
    tableApart := h.ready.tableApart
    keys := fun p hp hk ↦ hp.elim (fun hp ↦ I.keys p hp hk) fun hp ↦ by
      obtain ⟨c, hc, hq⟩ := live hp
      exact ((h.image (keysCell tb, 24) (List.mem_append_right _ (List.mem_map.2 ⟨_, ready_listed.2.2.2.2.2.1, rfl⟩))).2 p hk).2 c hc hq
    objects := ⟨fun q hq hX ↦ hq.elim (fun hq ↦ hMx q hq hX) fun hq ↦ by
      obtain ⟨c, hc, hq⟩ := live hq
      exact (h.extra q hX).2.2.2 c hc hq, fun q hq hX ↦ by
      obtain ⟨-, h2, h3, h4⟩ := h.extra q hX
      rcases hq with hq | hq | ⟨c, hc, hq⟩
      · exact h3 hq
      · exact isNone_not_some hq h2
      · exact h4 c hc hq⟩ }

end

/-- **An error return leaves no block of the call's behind.** `prove_after_error` with one more fact (`OnlyTables`): at the return, the live blocks are those that were live at the call, each once
and none more, and, if this call built `TABLES`, its buffers. `TABLES` is built once in the process, so a later call adds nothing. This is for each refusal before `cpu::prove`'s call: `start` refuses
the input, wherever it is in its work, or the rate or the buffer is bad. It says nothing of a refusal by `cpu::prove`. -/
theorem prove_error_leaks_nothing [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw So : Nat} {t : Option GPowHdr} {Block : Type}
    {C₀ : Callees (EntryTypes RunTrace Block)} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (B : ProveLibrary b.rt b.S Sw So tb cell off)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (I : LegalCall b x R tb cell off M t) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hlk : ExecLink) (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb) :
    Eventually (step1 Host.exe) (fun st ↦ RunsBy Host.exe (CallsCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st ∧
      (CallsCpuProve b tb cell off (callMem tb M t) x st ∨ AllocAbort st ∨ (ReturnK C₀ b tb x st ∧
      ∃ σ t', RtAt b.rt σ st.data.dmem ∧ (∀ q, σ.own q → b.σ₀.own q ∨ (b.m0.dmem.get? q).isNone) ∧ KeptState σ tb off (withTables M st.data.dmem) t' st.data ∧
        (∀ c ∈ b.σ₀.live, c ∈ σ.live ∧ ((∃ q, InRange c.1 c.2 q ∧ CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q) →
          ∀ q, InRange c.1 c.2 q → ¬ KeptByte σ tb (withTables M st.data.dmem) t' q ∧ ¬ InRegions execOnly.readOnly q)) ∧
        (∀ c ∈ σ.live, c ∈ b.σ₀.live ∨ ∀ q, InRange c.1 c.2 q → b.σ₀.own q ∨ (b.m0.dmem.get? q).isNone) ∧
        OnlyTables b.σ₀.live σ.live b.m0.dmem st.data.dmem ∧
        ∀ (b' : ProverX64V3Clmul.Shim.Ctx) (x' : ProverAsm.Statement.Input) (R' : BitVec 64 → Prop), b'.rt = b.rt →
        CallerKeeps b.rt σ tb (withTables M st.data.dmem) t' st.data b'.σ₀ b'.m0 → Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b'.k → CallerInput b' x' R' →
        (∀ q, CallByte (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 R' b'.buf b'.cap b'.m0 q →
          ¬ KeptByte σ tb (withTables M st.data.dmem) t' q ∧ ¬ InRegions execOnly.readOnly q) →
        ∃ t'', LegalCall b' x' (InMem R' b'.m0.dmem) tb cell off (withTables M st.data.dmem) t'' ∧
          ExecOnlyAt b'.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 (InMem R' b'.m0.dmem) b'.buf b'.cap b'.m0 ∧
          ∀ q, withTables M st.data.dmem q → ¬ InRegions execOnly.readOnly q))) ⟨b.m0, Host.addrOf b.k⟩ := by
  refine (eventually_runsBy (R := CallsCpuProve b tb cell off (callMem tb M t) x) (fun _ ↦ .inl) ?_).mono fun _ h ↦ h.symm
  have b1 := B.build
  have b2 := B.once
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  obtain ⟨-, -, c3⟩ := execCode_of_listPlaced hl
  obtain rfl := I.cellEq
  refine (prove_to_return (C := C₀) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl I.inputHole I.apart hp
    (fun m _ hm ↦ (hstart _ _ _ _ _ m hm).mono fun _ h ↦ h.imp_right fun h ↦ h.resolve_right id) hpath I.keys I.inputMapped I.live
    hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1 fun rt O hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_to (S := b.S) shimRepr hkd hkh B.df hf (by omega) O).mono fun st h ↦
      h.imp ?_ (Or.imp_right ?_)
  · rintro ⟨hpc, hok, σ, program, bl, a1, a2, a3, a4, a5, a6, a7, a8⟩
    exact ⟨hpc, hok, σ, program, bl, ⟨a1, a2, a3, callerPlaces_of I.hyp.toEntryBase a6 a5⟩, ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3, a4.2,
      fun hρ ↦ publish_start a2 a3 a7 hρ hpath⟩
  rintro ⟨h1, σ, t', hk⟩
  have hK := hk.state I hxo hMx
  refine ⟨h1, σ, t', ⟨hk.inv, hk.live, hk.got⟩, hk.fresh, hK, fun c hc ↦ ⟨hk.blocks c hc, fun hq q hx ↦ ⟨hK.off_block hk.live (hk.blocks c hc) (hk.callers c hc hq) q hx,
    hK.objects.2 q (.inr (.inr ⟨c, hk.blocks c hc, hx⟩))⟩⟩, hk.new, hk.tables I.hyp.rt.2.2.1 I.ready.tables, fun b' x' R' hrt k hp' C hobj ↦ ?_⟩
  obtain ⟨t'', hK', hs⟩ := hK.keep hk.live hk.got k
  exact ⟨t'', I.later hK' hp' (C.toProve (hrt ▸ k.rt) k.hole) fun q hq hx ↦ (hobj q hq).1 (hs q hx), hK'.execOnlyAt hxo fun q hq ↦ (hobj q (hq.imp_left And.left)).2, hK'.mem_off⟩

/-- **A call after an error return.** `I` to `hMx`: the first call is legal (it can be a later one itself). `st` is a state that its run reaches, without `cpu::prove`'s call before it
(`RunsBy`), which says nothing where the arguments fail `ArgsOk`. It is one of three:

- `cpu::prove`'s call, with its facts (`CallsCpuProve`);
- `AllocAbort`: a failed allocation of `start`, no capacity overflow. Prove's own code allocates nothing before `cpu::prove`'s call;
- the return, with an error of the input. The runtime is at `σ` (`RtAt`), owns only what it owned at the call or what was unmapped there, and the process is in `KeptState`.
  Each block that was live at the call is live, and one that holds a byte of the call's own objects has no kept byte, so the caller may free it (`CallerKeeps.free`). Each other live block,
  such as a buffer of `TABLES` that this call built, was the runtime's or unmapped at the call: it is off the caller's stack and its other memory.
  After the caller's own steps (`CallerKeeps`) **each new call `b'` of this thread is legal**, with the premises
  `ExecOnlyAt` and `hMx` of `prove_published`, if the caller gives its own part: Prove's code at `b'.k`, `CallerInput`, and its objects off the bytes that the process keeps and off the
  executor's read-only objects. No other premise is on the state. -/
theorem prove_after_error [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw So : Nat} {t : Option GPowHdr} {Block : Type}
    {C₀ : Callees (EntryTypes RunTrace Block)} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (B : ProveLibrary b.rt b.S Sw So tb cell off)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (I : LegalCall b x R tb cell off M t) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hlk : ExecLink) (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb) :
    Eventually (step1 Host.exe) (fun st ↦ RunsBy Host.exe (CallsCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st ∧
      (CallsCpuProve b tb cell off (callMem tb M t) x st ∨ AllocAbort st ∨ (ReturnK C₀ b tb x st ∧
      ∃ σ t', RtAt b.rt σ st.data.dmem ∧ (∀ q, σ.own q → b.σ₀.own q ∨ (b.m0.dmem.get? q).isNone) ∧ KeptState σ tb off (withTables M st.data.dmem) t' st.data ∧
        (∀ c ∈ b.σ₀.live, c ∈ σ.live ∧ ((∃ q, InRange c.1 c.2 q ∧ CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q) →
          ∀ q, InRange c.1 c.2 q → ¬ KeptByte σ tb (withTables M st.data.dmem) t' q ∧ ¬ InRegions execOnly.readOnly q)) ∧
        (∀ c ∈ σ.live, c ∈ b.σ₀.live ∨ ∀ q, InRange c.1 c.2 q → b.σ₀.own q ∨ (b.m0.dmem.get? q).isNone) ∧
        ∀ (b' : ProverX64V3Clmul.Shim.Ctx) (x' : ProverAsm.Statement.Input) (R' : BitVec 64 → Prop), b'.rt = b.rt →
        CallerKeeps b.rt σ tb (withTables M st.data.dmem) t' st.data b'.σ₀ b'.m0 → Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b'.k → CallerInput b' x' R' →
        (∀ q, CallByte (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 R' b'.buf b'.cap b'.m0 q →
          ¬ KeptByte σ tb (withTables M st.data.dmem) t' q ∧ ¬ InRegions execOnly.readOnly q) →
        ∃ t'', LegalCall b' x' (InMem R' b'.m0.dmem) tb cell off (withTables M st.data.dmem) t'' ∧
          ExecOnlyAt b'.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 (InMem R' b'.m0.dmem) b'.buf b'.cap b'.m0 ∧
          ∀ q, withTables M st.data.dmem q → ¬ InRegions execOnly.readOnly q))) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_error_leaks_nothing hl hp B hpath I hxo hMx hlk hstart).mono fun _ h ↦ ⟨h.1, h.2.imp_right (Or.imp_right fun ⟨h0, σ, t', h1, h2, h3, h4, h5, _, h6⟩ ↦
    ⟨h0, σ, t', h1, h2, h3, h4, h5, h6⟩)⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.KeptState.keep
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallerKeeps.free
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallerKeeps.malloc
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallerKeeps.write
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallsCpuProve.published
#guard_axioms ProverAsm.Contract.Prove.ReturnKept.state
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_error_leaks_nothing
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_after_error
