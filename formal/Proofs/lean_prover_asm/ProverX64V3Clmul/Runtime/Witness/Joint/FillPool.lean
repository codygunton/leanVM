module

public import ProverAsm.Witness.ColdFill
public import ProverX64V3Clmul.Shim.PoolEntry.PlacementStatement
import ProverAsm.Contract.Prove.ReadyState
import ProverAsm.Layout.X64.Build.S4.Args
import ProverAsm.Runtime.LibcWitness.DispatchRoom
import ProverX64V3Clmul.Runtime.Join
import ProverX64V3Clmul.Runtime.OwnFrame
import ProverAsm.Heavy

/-!
# One state at the entry of a table's fill with the pool ready (x86-64)

**`fill_entry_placed`**: at one state, the entry of `SET`'s fill, `Entry` with the pool ready and the pool's placement (`PoolPlacement`) hold together. This is on each host with the facts of `HostFacts`, for each stack of at most
`0x1000000` bytes. The state is the one of `ColdFill.lean`, but `TOPOLOGY` counts one thread there, not two.

**What it does not show**: a pool of two threads or more. With one thread the prover sets no pool up, and the clauses of `PoolReady`, `SharedApart` and `PoolPlacement` on the pool's memory and on its other threads say nothing.
-/

namespace ProverAsm.Witness.ColdFill

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Layout ProverAsm.Layout.TableFill
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64

@[expose] public section

section
variable [Kraken.Labels] (G C : Label → Nat)

/-- The memory `dC` with one thread in `TOPOLOGY`. -/
def dO : DataMem := (dC G C).insert (addrOf topologyLabel) 1

/-- The state at the fill's entry. -/
def mO : MachineData := { mC G C with dmem := dO G C }

/-- **The call**: `SET`'s fill, with one thread detected, so the pool is ready; `B` bytes of stack for the C library, `S` for the fill. -/
def callO (B S : Nat) : Call := { callC G C B S with m0 := mO G C, cold := none }

end

end

public section

/-! ## The same call in another memory -/

section
variable [Kraken.Labels] {c : Call} {d' : DataMem} {q : BitVec 64}

/-- The call `c` in the memory `d'`, with the pool ready. -/
abbrev inMem (c : Call) (d' : DataMem) : Call := { c with m0 := { c.m0 with dmem := d' }, cold := none }

/-- With one thread, what a dispatch reads does not depend on the memory. -/
theorem disp_one {σ : RtState} {T : Nat} {p wp cell : BitVec 64} {tbs : Nat → BitVec 64} {d d' : DataMem} (hT : T = 1) (h : DispatchReads p wp T cell d' q ∨ WorkerMem σ wp T tbs d' q) :
    DispatchReads p wp T cell d q ∨ WorkerMem σ wp T tbs d q := by
  have h1 : ¬ 2 ≤ T := by omega
  rcases h with (⟨h2, -⟩ | h) | ⟨i, hi, ⟨h2, -⟩ | h⟩ | ⟨h2, -⟩
  · exact absurd h2 h1
  · exact .inl (.inr h)
  · exact absurd h2 h1
  · exact .inr (.inl ⟨i, hi, .inr h⟩)
  · exact absurd h2 h1

theorem usable_move (hT : c.T = 1) (hk : Kept c.m0.dmem d') (h : c.Usable q) : (inMem c d').Usable q where
  mapped := hk q h.mapped
  pool hx := by
    have h1 : ¬ 2 ≤ c.T := by omega
    refine h.pool ?_
    rcases hx with ⟨h2, -⟩ | hx | ⟨i, hi, ⟨h2, -⟩ | hx⟩ | ⟨h2, -⟩
    · exact absurd h2 h1
    · exact .inr (.inl hx)
    · exact absurd h2 h1
    · exact .inr (.inr (.inl ⟨i, hi, .inr hx⟩))
    · exact absurd h2 h1
  off := h.off
  stack := h.stack

theorem rtPre_move {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData} (h : RtPre rt S σ m) (hk : Kept m.dmem d') (ho : ∀ p, σ.own p → d'.get? p = m.dmem.get? p)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, d'.get? (gotAddr l + BitVec.ofNat 64 i) = m.dmem.get? (gotAddr l + BitVec.ofNat 64 i)) : RtPre rt S σ { m with dmem := d' } := by
  obtain ⟨⟨a1, a2, a3⟩, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨b1, b2, b3⟩ := RtAt.of_keep (d' := d') ⟨h1, h2, h4⟩ hk ho hg
  exact ⟨⟨a1, a2, fun i hi ↦ hk _ (a3 i hi)⟩, b1, b2, h3, b3, h5⟩

theorem shared_move {σ : RtState} {S T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {rs ro : List (BitVec 64 × Nat)} {m : MachineData} (hT : T = 1) (h : SharedApart σ S p wp T cell sc rs m ro) :
    SharedApart σ S p wp T cell sc rs { m with dmem := d' } ro := by
  have h1 : ¬ 2 ≤ T := by omega
  obtain ⟨-, a1, a2, a3, -, -⟩ := h
  exact ⟨fun _ hq ↦ absurd hq.1 h1, a1, a2, fun q hq ↦ a3 q (disp_one hT hq), fun h ↦ absurd h h1, fun h ↦ absurd h h1⟩

/-- **`Entry` for one worker in another memory**: the runtime, the pool, the words, the read-only data and `TABLES` hold there, and the arguments' bytes are the same. -/
theorem entry_move (E : Entry c) (hT : c.T = 1) (hk : Kept c.m0.dmem d') (hrt : RtPre c.rt c.S c.σ { c.m0 with dmem := d' }) (hP : PoolReady c.σ c.T c.pool c.wp c.cell c.sc d')
    (h1 : WordAt d' (addrOf inTaskTlsIndexLabel + 8#64) 8 0) (h2 : WordAt d' c.it 1 0) (hs : SelfAt d' (reg c.m0 .rdi) c.kind) (hr : ∀ q, c.a.reads q → d'.get? q = c.m0.dmem.get? q)
    (h3 : VtablesAt d' tableFillVtables) (h4 : ∀ t ∈ tableFillTables ++ unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables, ProverAsm.Statement.TableDataAt d' t)
    (h5 : ProverAsm.Statement.TranscriptTier.RcAt d') (h6 : GPowInitVtableAt d') (h7 : GPowTablesAt c.σ d') (h8 : TablesBuilt d') (hb : gPowBlocks d' = gPowBlocks c.m0.dmem) : Entry (inMem c d') := by
  have word : ∀ {a : BitVec 64} {n : Nat}, UsizeAt d' a n → (∀ i < 8, c.a.reads (a + BitVec.ofNat 64 i)) → UsizeAt c.m0.dmem a n := fun h hi ↦
    ProverAsm.Contract.Layout.usizeAt_agree h fun i h8 ↦ (hr _ (hi i h8)).symm
  have hsrc : ∀ q, (inMem c d').Src q → c.Src q := fun q h ↦ by
    rcases h with h | h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl (hb ▸ h))))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))
  exact {
    df := E.df
    align := E.align
    rtPre := hrt
    ready := hP
    shared := shared_move hT E.shared
    scr := E.scr
    panicNw := E.panicNw
    tlsNw := E.tlsNw
    tlsWord := h1
    inTask := h2
    self := hs
    rcx := E.rcx
    winLen := E.winLen
    winsH := E.winsH
    rowsLe := E.rowsLe
    keccakIn := E.keccakIn
    ctxAt := E.det d' hr
    winAt := ProverAsm.Layout.X64.Build.S4.windowsAt_agree E.winAt fun q hq ↦ hr q (by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact E.wslReads i (E.winLen ▸ hi))
    ctxNw := E.ctxNw
    wslNw := E.wslNw
    det := fun d hd ↦ E.det d fun q hq ↦ (hd q hq).trans (hr q hq)
    ctxReads := E.ctxReads
    wslReads := E.wslReads
    selfReads := E.selfReads
    rowsReads := fun ta h ↦ E.rowsReads ta (word h fun i hi ↦ by rw [ProverAsm.Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add]; exact E.ctxReads (24 + i) (by omega))
    padReads := fun pp h ↦ E.padReads pp (word h fun i hi ↦ by rw [ProverAsm.Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add]; exact E.ctxReads (8 + i) (by omega))
    vts := h3
    tables := h4
    rc := h5
    gInitVt := h6
    rodNw := E.rodNw
    gTables := h7
    built := h8
    readsGt := fun q hq ↦ ⟨(E.readsGt q hq).1, fun h ↦ (E.readsGt q hq).2 (hb ▸ h)⟩
    gbRod := fun q hq ↦ E.gbRod q (hb ▸ hq)
    src := fun q hq ↦ (E.src q (hsrc q hq)).imp_left (usable_move hT hk)
    wsUse := fun q hq ↦ ⟨usable_move hT hk (E.wsUse q hq).1, fun h ↦ (E.wsUse q hq).2.1 (disp_one hT h), (E.wsUse q hq).2.2⟩
    wsNw := E.wsNw
    wsPw := E.wsPw }

end

/-! ## The state -/

variable [Kraken.Labels] {G C : Label → Nat} {B S : Nat}

theorem topoO : (dO G C).get? (addrOf topologyLabel) = some 1 := by
  unfold dO
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert_self]

theorem sameO {q : BitVec 64} (h : q ≠ addrOf topologyLabel) : (dO G C).get? q = (dC G C).get? q := by
  unfold dO
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
  exact ite_eq_right (by simpa using fun e : addrOf topologyLabel = q ↦ h e.symm)

theorem keptO {q : BitVec 64} (h : ((dC G C).get? q).isSome) : ((dO G C).get? q).isSome := by
  by_cases e : q = addrOf topologyLabel
  · rw [e, topoO]
    rfl
  · rwa [sameO e]

/-- `TOPOLOGY`'s first byte is in its 24 bytes. -/
theorem topo_in : InRange (addrOf topologyLabel) 24 (addrOf topologyLabel) := by
  simpa using ProverAsm.Runtime.inRange_add (a := addrOf topologyLabel) (n := 24) (i := 0) (by decide)

theorem topo_low (hF : HostFacts G C) : 0x1000000 ≤ (addrOf topologyLabel).toNat ∧ (addrOf topologyLabel).toNat < 0x5000000 := static_low hF two_statics.1 topo_in

/-- A byte that is outside the statics is not `TOPOLOGY`'s. -/
theorem ne_of_high (hF : HostFacts G C) {q : BitVec 64} (h : q.toNat < 0x1000000 ∨ 0x5000000 ≤ q.toNat) : q ≠ addrOf topologyLabel := fun e ↦ by
  have := topo_low hF
  rw [← e] at this
  omega

/-- From the image on, past its windows, the memory is that of `ColdFillState.lean`. -/
theorem sameO_far (hF : HostFacts G C) {q : BitVec 64} (h : 0x5000000 ≤ q.toNat) : (dO G C).get? q = (dC G C).get? q := sameO (ne_of_high hF (.inr h))

/-- A byte of another static is not `TOPOLOGY`'s. -/
theorem ne_of_static (hF : HostFacts G C) {s : Label × Nat} (hs : s ∈ proveImageAll.statics) (h : s ≠ (topologyLabel, 24)) {q : BitVec 64} (hq : InRange (addrOf s.1) s.2 q) : q ≠ addrOf topologyLabel := fun e ↦
  h (WarmProve.static_one hF hs two_statics.1 hq (e ▸ topo_in))

theorem ne_of_fixed (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) {q : BitVec 64} (hq : InRange r.1 r.2 q) : q ≠ addrOf topologyLabel := fun e ↦
  (link_ok hF).off r hr _ (List.mem_map.mpr ⟨_, two_statics.1, rfl⟩) q hq (e ▸ topo_in)

theorem fileO (hF : HostFacts G C) : FileAt proveImageAll (dO G C) := (fileC hF).of_same fun _ hr _ hq ↦ sameO (ne_of_fixed hF hr hq)

theorem gptO (hF : HostFacts G C) {i : Nat} (hi : i < 56) : (dO G C).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) = (dC G C).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) :=
  sameO (ne_of_static hF two_statics.2.1 (Ne.symm two_statics.2.2) (ProverAsm.Runtime.inRange_add hi))

theorem blocksO (hF : HostFacts G C) : gPowBlocks (dO G C) = gPowBlocks (dC G C) := gPowBlocks_same fun _ hi ↦ gptO hF hi

theorem block_at (hF : HostFacts G C) {q : BitVec 64} (h : InRegions (gPowBlocks (dC G C)) q) :
    (0x10000020 ≤ q.toNat ∧ q.toNat < 0x10080020) ∨ (0x10080030 ≤ q.toNat ∧ q.toNat < 0x10100030) := by
  obtain ⟨b, hb, h⟩ := h
  rw [(tables_at hF).2.2] at hb
  exact live_at hb h

/-- The cell of `WORKER_ID`, by address. -/
theorem workerO (hF : HostFacts G C) {q : BitVec 64} (h : InRange (tbP + addrOf workerIdDtpoffLabel) 8 q) : 0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0 := by
  have h1 := localC hF proveImageAll_statics.worker h
  have h2 : C workerIdDtpoffLabel + 8 ≤ 160 := (hF.cell _ proveImageAll_statics.worker).2
  dsimp only at h1
  omega

theorem rtPreO (hF : HostFacts G C) (hS : S ≤ 0x1000000) : RtPre (wrt B) S σC (mO G C) :=
  rtPre_move (rtPreC (B := B) hF hS) (fun _ ↦ keptO) (fun p hp ↦ sameO (ne_of_high hF (by have := own_iff.1 hp; omega))) fun l hl i hi ↦ sameO (ne_of_high hF (by
    obtain ⟨e, -, h⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e, ProverAsm.Witness.EntryLoaded.nat_add (by omega)]
    omega))

theorem topo_byte (hF : HostFacts G C) {i : Nat} (hi : i < 24) : (dO G C).get? (addrOf topologyLabel + BitVec.ofNat 64 i) = some (if i = 0 then 1 else 0) := by
  by_cases h0 : i = 0
  · subst h0
    rw [show addrOf topologyLabel + BitVec.ofNat 64 0 = addrOf topologyLabel from BitVec.add_zero _, topoO]
    rfl
  obtain ⟨⟨-, h2⟩, -⟩ := windows_at hF
  have e : addrOf topologyLabel = BitVec.ofNat 64 topoAt := (WarmProve.static_at hF two_statics.1).1
  have hne : addrOf topologyLabel + BitVec.ofNat 64 i ≠ addrOf topologyLabel := fun h ↦ by
    have := congrArg BitVec.toNat h
    rw [e, ProverAsm.Witness.EntryLoaded.nat_add (by omega), ProverAsm.Witness.EntryLoaded.nat_ofNat (by omega)] at this
    omega
  rw [sameO hne, e, ← BitVec.ofNat_add, dC, dX_at (by omega), bytC_topo h2 hi, ite_eq_right h0, ite_eq_right h0]

theorem topologyO (hF : HostFacts G C) : TopologyAt 1 (dO G C) := by
  have key : ∀ {o n v : Nat}, o + n ≤ 24 → v < 256 ^ n → (∀ i < n, (if o + i = 0 then (1 : UInt8) else 0) = UInt8.ofNat (v / 256 ^ i)) →
      WordAt (dO G C) (addrOf topologyLabel + BitVec.ofNat 64 o) n v := fun hn hv h ↦
    wordAt_of_digits hv fun i hi ↦ by rw [ProverAsm.Runtime.add_ofNat_add, topo_byte hF (by omega), h i hi]
  refine ⟨1, 0, ?_, key (o := 8) (by decide) (by decide) (by decide), key (o := 16) (by decide) (by decide) (by decide), rfl, Nat.le_refl _⟩
  have h := key (o := 0) (n := 8) (v := 1) (by decide) (by decide) (by decide)
  rwa [show addrOf topologyLabel + BitVec.ofNat 64 0 = addrOf topologyLabel from BitVec.add_zero _] at h

theorem cell_ne (hF : HostFacts G C) {q : BitVec 64} (h : InRange (scratchCell tbP (C scratchDtpoffLabel)) scratchCellBytes q) : q ≠ addrOf topologyLabel := by
  obtain ⟨-, h1⟩ := scratch_addr hF
  have := scratchC hF (.inl h)
  exact ne_of_high hF (by omega)

theorem readyO (hF : HostFacts G C) : PoolReady σC 1 0 0 (tbP + addrOf workerIdDtpoffLabel) (callC G C B S).sc (dO G C) := by
  have h1 : ¬ 2 ≤ 1 := by decide
  obtain ⟨-, -, a1, a2, a3, a4, a5, a6, a7⟩ := readyC (B := B) (S := S) hF
  exact ⟨⟨topologyO hF, fun h ↦ absurd h h1, a1.of_agree fun i hi ↦ sameO (ne_of_high hF (by have := workerO hF (ProverAsm.Runtime.inRange_add hi); omega)),
    tlsScratch_congr a2 (fun _ ↦ keptO) fun _ _ q hq ↦ sameO (cell_ne hF hq), a3, a4, fun h ↦ absurd h h1, fun i hi ↦ keptO (a5 i hi),
    ProverX64V3Clmul.Runtime.NoPanic.of_agree a6 fun i hi ↦ sameO (ne_of_static hF dispatch_statics.2 (by decide +kernel) (ProverAsm.Runtime.inRange_add hi))⟩, a7, fun h ↦ absurd h h1, fun h ↦ absurd h h1,
    fun _ h0 hi _ ↦ absurd hi (by omega)⟩

theorem readC_ne (hF : HostFacts G C) {q : BitVec 64} (h : readC q) : q ≠ addrOf topologyLabel :=
  ne_of_high hF (by unfold readC at h; omega)

/-- **The fill's precondition holds there**, with the pool ready. -/
theorem entryO (hF : HostFacts G C) (hS : S ≤ 0x1000000) : Entry (callO G C B S) := by
  have E := entry (B := B) hF hS
  have hl := link_ok hF
  have hf := fileO hF
  refine entry_move E rfl (fun _ ↦ keptO) (rtPreO hF hS) (readyO (B := B) (S := S) hF)
    (E.tlsWord.of_agree fun i hi ↦ sameO (ne_of_fixed hF (tls_fixed inTask_tls) (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]; exact ProverAsm.Runtime.inRange_add (by omega))))
    ((taskC hF).2.2.of_agree fun i hi ↦ sameO (ne_of_high hF ?_)) trivial (fun q hq ↦ sameO (readC_ne hF hq)) (job_slots hl hf).2.1 (fun t ht ↦ hf.table t (rodata_tables ht))
    (hf.table _ (keccakFTables_sub (List.mem_singleton_self _))).1 (job_slots hl hf).2.2 (gPowTables_same E.gTables (fun _ hi ↦ gptO hF hi) fun q hq ↦ sameO (ne_of_high hF (by have := block_at hF hq; omega)))
    ((wordOf_congr fun i hi ↦ ?_).trans E.built) (blocksO hF)
  · have h : InRange (tbP + addrOf inTaskDtpoffLabel) 1 (tbP + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
    have := localC hF proveImageAll_statics.inTask h
    omega
  · rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact gptO hF (by omega)

/-- **The pool's placement there.** -/
theorem placementO (hF : HostFacts G C) (hS : S ≤ 0x1000000) : Wave0.Runtime.PoolPlacement σC 1 0 0 (tbP + addrOf workerIdDtpoffLabel) (callC G C B S).sc (dO G C) where
  scratch q hq hx := ((sharedC (B := B) hF hS).2.2.2.1 q (disp_one rfl hq)).2.2.2 (by rwa [List.append_nil])
  starts h := absurd h (by decide)
  tables i _ q hq hx := by
    have := static_low hF two_statics.2.1 hx
    rcases hq with hq | hq | ⟨h0, -⟩
    · have := scratchC hF (.inl hq)
      omega
    · have := workerO hF hq
      omega
    · omega
  buffers q hq := by
    have h := block_at hF (blocksO hF ▸ hq)
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases dispC hF (disp_one rfl hx) with hx | hx
      · omega
      · have := workerO hF hx
        omega
    · have := scratchC hF (regsC (G := G) (B := B) (S := S) hx)
      omega

/-- **What the clause on the fills asks of the state at a call holds at one state**: `SET`'s fill, one thread. -/
theorem fill_entry_placed (hF : HostFacts G C) (hS : S ≤ 0x1000000) : Entry (callO G C B S) ∧ Wave0.Runtime.PoolPlacement σC 1 0 0 (tbP + addrOf workerIdDtpoffLabel) (callO G C B S).sc (callO G C B S).m0.dmem :=
  ⟨entryO hF hS, placementO (B := B) hF hS⟩

end

#guard_axioms fill_entry_placed

end ProverAsm.Witness.ColdFill
