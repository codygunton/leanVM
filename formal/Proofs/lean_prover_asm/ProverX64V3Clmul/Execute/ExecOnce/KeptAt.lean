module

public import ProverX64V3Clmul.Execute.ExecOnce.LaterCall
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Contract.Prove.ReadyVocab
import ProverX64V3Clmul.Execute.ExecOnce.WholeImageOf
import ProverAsm.Heavy

/-!
# What Prove's call has kept at the build's end and after the trace's drop (x86-64)

- **`KeptState.at_cut`**: `KeptState` at 2656 and at 2658, for the memory that the process keeps there, from the clauses that `PublishedEnd.build` has: `loaded`, `ReadyFrom`, `BuildFrom`,
  `BuildRest`, and in the cut `PacketAt`, `RetainedAt`, `FixedByte` and `StaysAt`;
- `KeptCuts`, **`RetainedFromOf.kept`**: so it holds at 2656 and at 2658 of each run with the cuts of `PublishedEnd.build`.

The executor's objects and `TABLE` are none of `prove_execution`'s bytes: `StaysAt` keeps them over the build and the drop, `BuildFrom` from `cpu::prove`'s entry to the build's start.

**Open**: `KeptState` at Prove's return, from 2658 on.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem tableLabel tableBytes)
open ProverAsm.Model.Hints (babyTable)

@[expose] public section

/-- **`KeptState` at 2656 and at 2658** of the build's run from its start `m`: for the runtime, the pool and the scratches of the packet there, with the memory that the process
keeps (`WarmMem`) and `TABLE`'s blocks. A run from 2656 that does not reach 2658 is at a failed allocation. -/
def KeptCuts [Host] (Ep : MachineState → Prop) (rt : Runtime) (S k : Nat) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs)
    (m : MachineData) (cut : MachineState) : Prop :=
  BuildStopOf Ep rt k tb tlsOff m cut ∨ (cut.pc = Host.addrOf (k + 1856) ∧
    Eventually (step1 Host.exe) (fun joined ↦ BuildStopOf Ep rt k tb tlsOff m joined ∨ (joined.pc = Host.addrOf (k + 2009) ∧
      Eventually (step1 Host.exe) (fun stop ↦ BuildStopOf Ep rt k tb tlsOff m stop ∨ (stop.pc = Host.addrOf (k + 2656) ∧ ∃ σb T pool wp sc w,
        PacketAt rt S σb tb tlsOff x pi a hold (traceBlocks stop.data.dmem (proveBuildLoc.trace m)) m cut.data T pool wp sc w stop.data ∧
        (∃ t, KeptState σb tb tlsOff (WarmMem σb T pool wp sc (tb + addrOf workerIdDtpoffLabel) stop.data.dmem) t stop.data) ∧
        Eventually (step1 Host.exe) (fun ret ↦ AllocationStop ret ∨ (ret.pc = Host.addrOf (k + 2658) ∧ ∃ σd,
          PacketAt rt S σd tb tlsOff x pi a hold [] m cut.data T pool wp sc w ret.data ∧
          ∃ t, KeptState σd tb tlsOff (WarmMem σd T pool wp sc (tb + addrOf workerIdDtpoffLabel) ret.data.dmem) t ret.data)) stop)) joined)) cut)

end

public section

variable [Host] {Z M : BitVec 64 → Prop} {σ σ1 σ' : RtState} {m m1 m' : MachineData} {tb pool wp : BitVec 64} {off S T : Nat} {sc : Scratches} {t : Option GPowHdr} {a : BuildArgs}

/-- **`TABLE` at a state after the build's start `m1`**, with none of its bytes in the memory that is kept. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.StaysAt.table (Y : StaysAt S σ1 M tb (buildFreed a m1) m1 σ' T pool wp sc m') (K : RetainedAt σ1 M m1 σ' tb off T pool wp sc m')
    (hb : BuildFrom Z σ m S σ1 tb M t a m1) (I : WideImage S σ1 tb off m1) :
    ∃ t', DlogTableAt σ' m'.dmem t' ∧ ∀ p, WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m'.dmem p → ¬ TableMem t' p := by
  have hi : (addrOf tableLabel, tableBytes) ∈ imageList tb :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(tableLabel, tableBytes), by decide +kernel, rfl⟩))
  obtain ⟨hm1, h1⟩ := I.image _ hi
  have h2 := fun q hq ↦ (K.ready.image _ hi).2 q hq
  -- a byte of `TABLE` is in its static, or in a live block that the build hands to nobody
  have kind : ∀ {q}, TableMem t q → InRange (addrOf tableLabel) tableBytes q ∨ ∃ b ∈ σ1.live, InRange b.1 b.2 q ∧ b ∉ buildFreed a m1 ∧ ∀ p, InRange b.1 b.2 p → ¬ M p := by
    rintro q (hq | ⟨h, rfl, b, hb', hq⟩)
    · exact .inl hq
    · obtain ⟨-, -, -, -, -, hT⟩ := id hb.table
      exact .inr ⟨b, (hT.2.2.1 b hb').1, hq, hb.blocks h rfl b hb', fun p hp ↦ (hb.apart p (.inr ⟨h, rfl, b, hb', hp⟩)).1⟩
  have hla1 := K.ready.live
  have some1 : ∀ {q}, TableMem t q → (m1.dmem.get? q).isSome ∧ ¬ σ1.own q ∧ GotApart q 1 := fun hq ↦ hb.tableOff _ hq
  have Q : Quiet σ1 { σ' with tls := σ1.tls, thr := σ1.thr } m1.dmem m'.dmem (TableMem t) := {
    threads := ⟨rfl, rfl⟩
    live := hla1
    same := fun q hq ↦ (kind hq).elim
      (fun h ↦ Y.byte q (some1 hq).1 (h1 q h) (hb.apart q hq).1 (hb.apart q hq).2 fun hf ↦ I.imageOffFrame q ⟨_, hi, h⟩ ⟨_, List.mem_singleton_self _, hf⟩)
      fun ⟨b, hl, hx, hn, hM⟩ ↦ (Y.block b hl hn hM).2 q hx
    own := fun q hq ↦ (kind hq).elim (fun h ↦ (h2 q h).1) fun ⟨b, hl, hx, hn, hM⟩ ↦ by
      obtain ⟨i, hi, rfl⟩ := range_offset hx
      exact hla1.1 b (Y.block b hl hn hM).1 i hi
    keep := fun b hl ⟨q, hq, hx⟩ ↦ (kind hq).elim (fun h ↦ ((h1 q h).2 b hl hx).elim) fun ⟨c, hc, hx', hn, hM⟩ ↦ by
      obtain rfl := live_eq hb.live hl hc hx hx'
      exact (Y.block b hl hn hM).1
    new := fun b hl ↦ by
      by_cases h : Meets (TableMem t) b
      · obtain ⟨q, hq, hx⟩ := h
        refine .inl ((kind hq).elim (fun h ↦ ((h2 q h).2 b hl hx).elim) fun ⟨c, hc, hx', hn, hM⟩ ↦ ?_)
        obtain rfl := live_eq hla1 hl (Y.block c hc hn hM).1 hx hx'
        exact hc
      · exact .inr h }
  obtain ⟨t', ht, he, -⟩ := table_of_quiet hb.table (fun _ hp ↦ some1 hp) Q
  refine ⟨t', ht, fun p hp hq ↦ ?_⟩
  have hq := (he p).1 hq
  rcases Y.warm p hp with h | h | h | ⟨g, hg, hgl, h⟩
  · exact (hb.apart p hq).1 h
  · exact (some1 hq).2.1 h
  · exact isNone_not_some h (some1 hq).1
  · rcases kind hq with hx | ⟨b, hl, hx, hn, -⟩
    · exact (h1 p hx).2 g hgl h
    · exact hn (live_eq hb.live hl hgl hx h ▸ hg)

/-- **The executor's read-only objects at a state after the build's start `m1`**, as `cpu::prove`'s entry `m` has them. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.StaysAt.execFile (Y : StaysAt S σ1 M tb (buildFreed a m1) m1 σ' T pool wp sc m') (hr : ReadyFrom Z σ m σ1 tb off M m1)
    (hb : BuildFrom Z σ m S σ1 tb M t a m1) (hl : ExecLoaded Z σ m tb off) : FileAt execOnly m'.dmem := by
  have hs : execOnly.Sub execImage := by
    unfold execImage
    constructor <;> exact List.subset_append_right _ _
  refine (hl.file.of_sub hs).of_same fun r h q hq ↦ ?_
  have hf := hs.fixed h
  have hn := hl.off q ⟨r, hf, hq⟩
  have hsrc : ¬ SrcByte σ1 m1 q := fun h ↦ hn (hr.heap q h)
  refine (Y.byte q ?_ ⟨fun h ↦ hsrc (.inl h), fun b hb h ↦ hsrc (.inr (.inr ⟨b, hb, h⟩))⟩ (fun h ↦ hn (hr.src q h)) (fun h ↦ ?_) fun h ↦ hn (hb.code q h)).trans (hb.same q hn)
  · by_contra h
    exact hsrc (.inr (.inl (by simpa using h)))
  · obtain ⟨w, hw, hx⟩ := stat_image h
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨l, hx', rfl⟩ := List.mem_map.1 hw
      exact hl.link.link.off r hf _ (List.mem_map.2 ⟨l, (Image.sub_add_left proveImage execOnly).statics (proveAll_sameRest.statics l hx'), rfl⟩) q hq hx
    · obtain ⟨l, hx', rfl⟩ := List.mem_map.1 hw
      exact hl.link.cellsOff r (List.mem_append_left _ hf) _ (List.mem_map.2 ⟨l, (Image.sub_add_left proveImage execOnly).locals (proveAll_sameRest.locals l hx'), rfl⟩) q hq hx

/-- **`KeptState` at the build's end and after the trace's drop.** `hl`, `hI`: `cpu::prove`'s entry `m`. `hr`, `hb`, `I`: the build's start `m1`. The others: the state `m'`, with the pool
and the scratches of its packet. -/
theorem KeptState.at_cut {R : BitVec 64 → Prop} {buf : BitVec 64} {n unit cap : Nat} (hl : ExecLoaded Z σ m tb off) (hI : CallImage proveImageAll σ tb off n unit R buf cap m)
    (hr : ReadyFrom Z σ m σ1 tb off M m1) (hb : BuildFrom Z σ m S σ1 tb M t a m1) (I : WideImage S σ1 tb off m1) (K : RetainedAt σ1 M m1 σ' tb off T pool wp sc m')
    (Y : StaysAt S σ1 M tb (buildFreed a m1) m1 σ' T pool wp sc m') (hfix : ∀ q, FixedByte q → m'.dmem.get? q = m1.dmem.get? q) (htb : sc.tbs 0 = tb) (hoff : sc.off = off)
    (hP : PoolReady σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc m'.dmem) (hpl : 2 ≤ T → PoolPlaces σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc m'.dmem) :
    ∃ t', KeptState σ' tb off (WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m'.dmem) t' m' := by
  obtain ⟨t', ht, ha⟩ := Y.table K hb I
  exact ⟨t', {
    ready := K.ready.ready
    safe := K.ready.safe
    map := K.ready.map
    image := K.ready.image
    hole := K.ready.hole
    file := I.file.of_same fun r h q hq ↦ hfix q ⟨r, h, hq⟩
    loader := I.loader.of_same fun r h q hq ↦ hfix q ⟨r, h, hq⟩
    execFile := Y.execFile hr hb hl
    table := ht
    tableApart := ha
    keys := K.keys_off hI htb hoff hP hpl
    objects := K.objects_off hr hl }⟩

/-- **`KeptState` on the build's run**, at 2656 and at 2658, for the cuts that `PublishedEnd.build` has. -/
theorem _root_.ProverAsm.Contract.Prove.Handoff.RetainedFromOf.kept {R : BitVec 64 → Prop} {buf : BitVec 64} {n unit cap : Nat} {rt : Runtime} {k : Nat} {x : ProverAsm.Statement.Input}
    {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {cut : MachineState} {Ep : MachineState → Prop} (h : RetainedFromOf Ep Z σ m rt S k σ1 tb off x pi hold a m1 cut) (hl : ExecLoaded Z σ m tb off)
    (hI : CallImage proveImageAll σ tb off n unit R buf cap m) : KeptCuts Ep rt S k tb off x pi hold a m1 cut := by
  obtain ⟨-, B, M, t, hr, hb, h⟩ := h
  have kept : ∀ {σ' T pool wp sc w freed c m'}, PacketAt rt S σ' tb off x pi a hold freed m1 c T pool wp sc w m' → RetainedAt σ1 M m1 σ' tb off T pool wp sc m' →
      (∀ q, FixedByte q → m'.dmem.get? q = m1.dmem.get? q) → StaysAt S σ1 M tb (buildFreed a m1) m1 σ' T pool wp sc m' →
      ∃ t', KeptState σ' tb off (WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m'.dmem) t' m' := fun P K hf Y ↦ by
    obtain ⟨-, -, -, -, htb, hoff, -, hP, hpl, -⟩ := P
    exact KeptState.at_cut hl hI hr hb B.image K Y hf htb hoff hP hpl
  exact h.imp_right fun ⟨p, _, _, hx⟩ ↦ ⟨p, hx.mono fun _ hx ↦ hx.imp_right fun ⟨p, _, hx⟩ ↦ ⟨p, hx.mono fun _ hx ↦ hx.imp_right fun ⟨p, hx⟩ ↦
    let ⟨σb, T, pool, wp, sc, _, w, _, _, _, _, P, _, _, _, _, K, hf, Y, _, hx⟩ := hx
    ⟨p, σb, T, pool, wp, sc, w, P, kept P K hf Y, hx.mono fun _ ⟨p, σd, _, P', _, _, _, _, _, _, K', hf', Y'⟩ ↦ .inr ⟨p, σd, P', kept P' K' hf' Y'⟩⟩⟩⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverAsm.Contract.Prove.EntryImage.StaysAt.table
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.KeptState.at_cut
#guard_axioms ProverAsm.Contract.Prove.Handoff.RetainedFromOf.kept
