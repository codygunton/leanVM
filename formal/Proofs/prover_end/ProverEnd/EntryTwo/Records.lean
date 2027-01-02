import ProverEnd.EntryTwo.Rows
import ProverX64V3Clmul.Shim.InputTarget
import ProverX64V3Clmul.Shim.ProveJoin.Example.Values
import ProverAsm.Heavy

/-!
# The input's records and their decoder, in a process with two threads (x86-64)

Each theorem has no premise. The process is that of `States.lean`, with the limits that are said there.

- **`records_later`**, **`records_firstUse`** (C11.01): a proper call of Prove on `vInput`, an input with hints, a list of sizes, a name and a stream. Its records are in the memory of the call, and all premises of `AdmitInput` hold. The pool has two threads and is ready; or two threads are detected and no pool is there.
- **`decode_later`**, **`decode_firstUse`** (C11.02): one execution of Prove comes to its call of `start` with all premises of `DecodeMappedRecords`, and in that state the pool is as at the entry: ready with two threads, the second one in the library's state; or not there, with two threads detected.

**Not said**: what the two calls come to. The input of the two theorems on `start` has no hints.
-/

namespace ProverEnd.EntryTwo

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt Seen)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement ProverAsm.Statement.Closed
open ProverAsm.Model
open ProverAsm.Witness ProverAsm.Witness.ColdLib
open ProverX64V3Clmul.DispKit (LibDf Trace)
open ProverX64V3Clmul.Shim.ProveJoin ProverX64V3Clmul.Shim.ProveJoin.Example
open Deployment.C11.Target (AdmitInput DecodeMappedRecords RawAt admitInput decodeMappedRecords)
open Frozen.P06 (AllocationAbort RandomBytesEnd SeedLinked SeedStacks StartPostTables StartWrites pinnedFns seedLinked_of startPre_fixed)

/-! ## C11.01 -/

/-- **The premises of both parts of `AdmitInput`** for the input `x` with the records `A`, which are in the memory of `m` at the address in RDI and readable in `R`. -/
structure Records (x : Input) (A : Areas) (R : BitVec 64 → Prop) (m : MachineData) : Prop where
  encodes : Encodes x A
  few : A.instructions.length < 2 ^ 30
  decodes : ∀ rec ∈ A.instructions, ∃ op, ProverAsm.Model.Shim.decodeOp rec = .ok op ∧ op.Fits
  shaped : ∀ e ∈ x.adv.hints, e.2 ≠ [] ∧ ∀ h ∈ e.2, ProverAsm.Statement.Hint.Shaped h
  inside : ∀ rec ∈ A.hints, rec.getD 0 0 < A.instructions.length
  names : A.names.Nodup
  streams : (A.streams.map (·.1)).Nodup
  frame : x.adv.mainFrame < 2 ^ 32
  counts : A.instructions.length < 2 ^ 32 ∧ A.hints.length < 2 ^ 32 ∧ A.armSizes.length < 2 ^ 32 ∧ (nameBytes A.names).length < 2 ^ 32 ∧ A.names.length < 2 ^ 32 ∧ A.streams.length < 2 ^ 32 ∧ A.entries.length < 2 ^ 32 ∧ A.values.length < 2 ^ 32
  raw : ∃ i h a nb nl s e v, RawAt R m (reg m .rdi) (ProverAsm.Model.Shim.Header.ofInput x A i h a nb nl s e v) (ProverAsm.Model.Shim.Contents.ofAreas A)

/-- **With these premises `AdmitInput` gives its two conclusions**, so none is left out. -/
theorem Records.goes {x : Input} {A : Areas} {R : BitVec 64 → Prop} {m : MachineData} (h : Records x A R m) (H : AdmitInput) : ValidInput x ∧ InputAt R m.dmem (reg m .rdi) x := by
  obtain ⟨_, _, _, _, _, _, _, _, hr⟩ := h.raw
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h.counts
  exact ⟨H.1 x A h.encodes h.few h.decodes h.shaped h.inside h.names h.streams, H.2 x A R m _ _ _ _ _ _ _ _ _ h.encodes h.frame c1 c2 c3 c4 c5 c6 c7 c8 hr⟩

/-- No area of the records is empty. -/
def NoneEmpty (A : Areas) : Prop := A.instructions ≠ [] ∧ A.hints ≠ [] ∧ A.armSizes ≠ [] ∧ A.names ≠ [] ∧ A.streams ≠ [] ∧ A.entries ≠ [] ∧ A.values ≠ []

theorem none_empty : NoneEmpty vAreas := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact List.cons_ne_nil _ _

theorem fits_v : ProverAsm.Model.Segments.eventsFit vInput.adv = true := by decide +kernel

section
attribute [local instance high] instLabelsOfHost
attribute [local instance high] host2

private theorem records_at (m0 : MachineData) (ra : BitVec 64) : Records vInput vAreas (inR vInput vAreas) (atCall vInput vAreas ra m0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := admit_first
  exact ⟨h1, h2, h3, h4, h5, h6, h7, small_v.frame, small_v.counts, _, _, _, _, _, _, _, _, callM_raw (Nat.le_refl _) small_v⟩

end

/-- **C11.01 in a later call**: the records of an input with no empty area, in a proper call that finds a ready pool of two threads. -/
theorem records_later : ∃ (_ : Host) (p : Thread) (K : BitVec 64 → Prop) (σ : RtState) (m0 m : MachineData) (a : Args) (A : Areas),
    Library p ∧ Inv p σ K m0 ∧ Between p K σ m0 σ m ∧ ProperProve p K σ a m ∧ Records a.x A a.R m ∧ NoneEmpty A ∧ TopologyAt 2 m.dmem ∧ ¬ PoolUninit m.dmem ∧ σ.tls 1 ≠ 0 := by
  let _ : Host := host2
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨ra, h1, h2⟩ := ret_free
  have hv := ((records_at mR ra).goes admitInput).1
  exact ⟨hostU, thr, KW, σW, mR, atCall vInput vAreas ra mR, args vInput vAreas, vAreas, library, inv_U warm.inv, between_U (between warm), prove_U (proper_prove warm small_v hv fits_v h1 h2) (by rw [ret_at small_v]; exact high h1), records_at mR ra, none_empty,
    topo_U.2 (two_kept warm warm_pool.1), fun hp ↦ warm_pool.2 ((pool_kept warm).1 (pool_U.1 hp)), second_thread⟩

/-- **The same at the first use of the pool.** -/
theorem records_firstUse : ∃ (_ : Host) (p : Thread) (K : BitVec 64 → Prop) (σ : RtState) (m0 m : MachineData) (a : Args) (A : Areas),
    Library p ∧ Inv p σ K m0 ∧ Between p K σ m0 σ m ∧ ProperProve p K σ a m ∧ Records a.x A a.R m ∧ NoneEmpty A ∧ TopologyAt 2 m.dmem ∧ PoolUninit m.dmem := by
  let _ : Host := host2
  obtain ⟨ra, h1, h2⟩ := ret_free
  have hv := ((records_at mT ra).goes admitInput).1
  exact ⟨hostU, thr, thr.file, σN, mT, atCall vInput vAreas ra mT, args vInput vAreas, vAreas, library, inv_U detected.inv, between_U (between detected), prove_U (proper_prove detected small_v hv fits_v h1 h2) (by rw [ret_at small_v]; exact high h1), records_at mT ra, none_empty,
    topo_U.2 (two_kept detected two_detected), pool_U.2 ((pool_kept detected).2 no_pool)⟩

/-! ## C11.02 -/

/-- **The premises of `DecodeMappedRecords`** on the execution `r` at its place `i`, for the runtime's state `σ`. -/
structure DecodeAt [Host] (rt : ProverAsm.Runtime.Runtime) (S L Sw : Nat) (tls : BitVec 64) (off : Nat) (σ : RtState) (x : Input) (V : Seen) (e : BitVec 64) (r : Nat → MachineState) (i : Nat) : Prop where
  library : RuntimeContracts rt L Sw tls (tls + addrOf workerIdDtpoffLabel) off
  profile : GetenvDbgProfSpec rt L
  linked : SeedLinked pinnedFns
  flag : LibDf rt L tls off
  room : SeedStacks S L Sw
  code : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k ∧ (r i).pc = Host.addrOf k
  trace : Trace r
  base : (r 0).data.fsBase = Host.tp
  random : HrkCallsOn r rt L e V
  thread : σ.tls 0 = tls
  pre : ∃ R buf cap, ProverX64V3Clmul.Shim.StartK.StartPreK rt S (StartWrites tls) tls σ x R buf cap (r i).data
  mask : PathMaskAt (r i).data.dmem

section
variable [Host] {rt : ProverAsm.Runtime.Runtime} {S L Sw off : Nat} {tls : BitVec 64} {σ : RtState} {x : Input} {V : Seen} {e : BitVec 64} {r : Nat → MachineState} {i : Nat}

/-- **With these premises `DecodeMappedRecords` gives its conclusion**, so none is left out. -/
theorem DecodeAt.goes (h : DecodeAt rt S L Sw tls off σ x V e r i) : ∃ j, i ≤ j ∧ ((r j).pc = retOf (r i).data ∧ rspOf (r j).data = rspOf (r i).data + 8#64 ∧ StartPostTables rt S σ x (r i).data (r j).data ∨
    AllocationAbort (r j) ∨ RandomBytesEnd r V e i j) := by
  obtain ⟨k, hk, hpc⟩ := h.code
  obtain ⟨R, buf, cap, hp⟩ := h.pre
  exact (decodeMappedRecords (fns := pinnedFns) : DecodeMappedRecords pinnedFns rt S L Sw tls (tls + addrOf workerIdDtpoffLabel) off) h.library h.profile h.linked h.flag h.room k hk r i V e h.trace h.base h.random σ x R buf cap (r i).data (by rw [← hpc]) h.thread hp h.mask

/-- **An execution of Prove comes to its call of `start`** with these premises, and `TOPOLOGY` and `POOL` are as at the entry. -/
private theorem decode_at {b : ProverX64V3Clmul.Shim.Ctx} {R M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {tb : BitVec 64} {So Sc kp ke : Nat} (P : ProveRun r b x R M t tb off Sw So Sc kp ke V e) :
    ∃ i, DecodeAt b.rt b.S b.rt.budget Sw tb off b.σ₀ x V e r i ∧ ∀ l ∈ [(topologyLabel, 24), (poolLabel, 16)], ∀ q, InRange (addrOf l.1) l.2 q → (r i).data.dmem.get? q = b.m0.dmem.get? q := by
  have I := P.legal
  obtain ⟨i, -, m, hi, hat, hpre, -⟩ := (ProverAsm.Contract.Prove.to_start (PR := ProverAsm.Model.End.Repr.shimRepr) I.hyp I.image P.entry P.link.path I.hole I.ready.random I.live fun q hq hx ↦
    I.apart q (.inl (.inl (.inl (I.ready.tablesMem q hq)))) (.inr (.inl hx))).along_trace P.trace P.base P.start
  obtain ⟨ks, hks⟩ : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k :=
    P.listed (_, _) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 9) (a := ProverAsm.Statement.X64.proveFns) rfl, List.mem_of_getElem? (i := 8) rfl⟩)
  have b1 := P.library.build
  have b2 := P.library.worker
  have hf : ProverX64V3Clmul.Shim.Start.fsz = 976 := rfl
  refine ⟨i, {
    library := P.library.contracts
    profile := P.profile
    linked := seedLinked_of P.listed P.more P.tables
    flag := P.library.df
    room := ⟨by omega, by omega⟩
    code := ⟨ks, hks, by rw [hi]; exact hks.label (j := 0) rfl⟩
    trace := P.trace
    base := P.base
    random := P.random
    thread := I.ready.toReadyState.poolSt.elim fun _ h ↦ h.1.tls
    pre := ⟨R, b.buf, b.cap, by rw [hi]; exact startPre_fixed hpre⟩
    mask := by rw [hi]; exact ProverX64V3Clmul.Shim.StartK.pathMask_start I.image (ProverX64V3Clmul.Shim.StartK.pathMaskImage_iff.2 P.mask) hat }, fun l hl q hq ↦ ?_⟩
  rw [hi]
  refine hat.same q fun hx ↦ ?_
  have hm : l ∈ proveImageAll.statics := (by decide +kernel : ∀ l ∈ [(topologyLabel, 24), (poolLabel, 16)], l ∈ proveImageAll.statics) l hl
  exact ((I.image.held.held (addrOf l.1, l.2) (List.mem_append_right _ (List.mem_map.2 ⟨l, hm, rfl⟩))).2 q hq).2.2 (.inr (.inr (.inr (ProverAsm.Contract.Prove.stack_call.mp hx))))

private theorem pool_same {d d' : DataMem} (h : ∀ l ∈ [(topologyLabel, 24), (poolLabel, 16)], ∀ q, InRange (addrOf l.1) l.2 q → d'.get? q = d.get? q) : (TopologyAt 2 d → TopologyAt 2 d') ∧ (PoolUninit d' ↔ PoolUninit d) := by
  have hp : ∀ i < 4, d'.get? (addrOf poolLabel + 8#64 + BitVec.ofNat 64 i) = d.get? (addrOf poolLabel + 8#64 + BitVec.ofNat 64 i) := fun i hi ↦ h (poolLabel, 16) (by simp) _ (by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact ProverAsm.Runtime.inRange_add (by omega))
  exact ⟨fun ht ↦ ProverX64V3Clmul.Runtime.TopologyAt.of_agree ht fun i hi ↦ h (topologyLabel, 24) (by simp) _ (ProverAsm.Runtime.inRange_add (Nat.lt_of_lt_of_le hi (by decide))),
    fun hu ↦ hu.of_agree fun i hi ↦ (hp i hi).symm, fun hu ↦ hu.of_agree hp⟩

end

/-- **C11.02 in a later call**: at the call of `start` the pool is ready and has two threads. -/
theorem decode_later : ∃ (_ : Host) (rt : ProverAsm.Runtime.Runtime) (S L Sw : Nat) (tls : BitVec 64) (off : Nat) (σ : RtState) (x : Input) (V : Seen) (e : BitVec 64) (r : Nat → MachineState) (i : Nat),
    DecodeAt rt S L Sw tls off σ x V e r i ∧ TopologyAt 2 (r i).data.dmem ∧ ¬ PoolUninit (r i).data.dmem ∧ σ.tls 1 ≠ 0 := by
  obtain ⟨H, r, b, x, R, M, t, tb, off, Sw, S, Sc, kp, ke, V, eno, P, -, -, h1, h2, h3⟩ := proveRun_later
  obtain ⟨i, h, hs⟩ := decode_at P
  exact ⟨H, _, _, _, _, _, _, _, _, _, _, r, i, h, (pool_same hs).1 h1, fun hu ↦ h2 ((pool_same hs).2.1 hu), h3⟩

/-- **The same at the first use of the pool**: at the call of `start` two threads are detected and no pool is there. -/
theorem decode_firstUse : ∃ (_ : Host) (rt : ProverAsm.Runtime.Runtime) (S L Sw : Nat) (tls : BitVec 64) (off : Nat) (σ : RtState) (x : Input) (V : Seen) (e : BitVec 64) (r : Nat → MachineState) (i : Nat),
    DecodeAt rt S L Sw tls off σ x V e r i ∧ TopologyAt 2 (r i).data.dmem ∧ PoolUninit (r i).data.dmem := by
  obtain ⟨H, r, b, x, R, M, t, tb, off, Sw, S, Sc, kp, ke, V, eno, P, -, -, h1, h2⟩ := proveRun_firstUse
  obtain ⟨i, h, hs⟩ := decode_at P
  exact ⟨H, _, _, _, _, _, _, _, _, _, _, r, i, h, (pool_same hs).1 h1, (pool_same hs).2.2 h2⟩

end ProverEnd.EntryTwo

#guard_axioms ProverEnd.EntryTwo.records_later
#guard_axioms ProverEnd.EntryTwo.records_firstUse
#guard_axioms ProverEnd.EntryTwo.decode_later
#guard_axioms ProverEnd.EntryTwo.decode_firstUse
