module

public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Runtime.StopAbort
public import ProverX64V3Clmul.Pool.FinishCall.ToDrops
public import ProverX64V3Clmul.Runtime.HoleDispatch
public import ProverX64V3Clmul.Runtime.HoleClaims
import ProverAsm.Heavy

/-!
# `finish`, from its first block through the outputs' drops, leaves the hole alone (x86-64)

`finish_to_drops_hole`: `finish_to_drops` applied at the runtime `holeRt rt F.d`, which also owns the hole's bytes that are unmapped at
`L567`. What it asks there follows from the same at `rt` (`FinG.FinPre.hole` and the others: a byte that `finish` keeps off the runtime's
memory is data memory, so none of the hole's); its end says that the runtime's invariant holds at `L755`, so those bytes are still
unmapped: `HoleKept`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Trace (RowSet)

/-- `finish`'s values with the hole's bytes unmapped in `d0` owned by the runtime. -/
@[expose] public def FinG.holed (F : FinG) (d0 : DataMem) : FinG := { F with σ := withHole F.σ d0 }

public section

/-- The lanes of the first outputs are no more than all. -/
theorem lanesLen_mono (nl : Nat → Nat) : ∀ {i L : Nat}, i ≤ L → lanesLen nl i ≤ lanesLen nl L
  | _, 0, h => by rw [Nat.le_zero.1 h]
  | i, L + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact Nat.le_trans (lanesLen_mono nl (Nat.lt_succ_iff.1 h)) (Nat.le_add_right _ _)
    · exact Nat.le_refl _

section
variable [Host] {rt : Runtime} {d0 : DataMem} {S : Nat}

/-- **`__rust_alloc`'s contract with the hole owned.** -/
theorem rust_alloc_hole (h : RustAllocSpec rt S) : RustAllocSpec (holeRt rt d0) S := by
  intro σ m ⟨hpre, hrest⟩
  obtain ⟨σ0, rfl, hpre0, hn⟩ := rtPre_hole hpre
  exact (h σ0 m ⟨hpre0, hrest⟩).mono fun st ⟨hpc, hrsp, ⟨σ1, ha⟩, hdf⟩ ↦
    ⟨hpc, hrsp, ⟨withHole σ1 d0, allocated_hole ha hn⟩, hdf⟩

end

namespace FinG

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {q : BitVec 64}

omit [Kraken.Labels] in
/-- The hole's bytes that the runtime owns are unmapped at `L567`. -/
theorem holeFree_unmapped : ∀ q, HoleFree F.d q → (F.d.get? q).isNone := fun _ h ↦ h.2

theorem Still.hole (h : F.Still q) : (F.holed F.d).Still q :=
  ⟨h.m, offRt_hole holeFree_unmapped h.m h.off, h.stk, h.it, h.pool⟩

theorem Firm.hole (h : F.Firm q) : (F.holed F.d).Firm q := ⟨Still.hole h.toStill, h.steps, h.sv⟩

/-- **What holds at `L567`, with the hole owned.** -/
theorem FinPre.hole (h : F.FinPre rt) : (F.holed F.d).FinPre (holeRt rt F.d) where
  stack := { h.stack with }
  pool := {
    entry := fun tb ↦
      have e := h.pool.entry tb
      { rt := rtPre_withHole e.rt
        ready := poolReady_hole e.ready holeFree_unmapped
        shared := sharedApart_hole e.shared (poolBytes_mapped_of e.ready e.rt.2.2.1.2.2 e.shared.2.2.2.2.2)
            holeFree_unmapped
        scr := e.scr
        given := e.given
        ro := e.ro
        vt := fun q hq ↦ have ⟨a, b, c⟩ := e.vt q hq; ⟨a, not_own_withHole holeFree_unmapped a b, c⟩ }
    pub := { h.pool.pub with itOwn := not_own_withHole holeFree_unmapped h.pool.itM h.pool.pub.itOwn }
    tlt := h.pool.tlt
    itM := h.pool.itM
    itOff := offRt_hole holeFree_unmapped h.pool.itM h.pool.itOff
    roPass := h.pool.roPass }
  steps := { h.steps with
    lanes := fun j hj q hq ↦ ⟨Firm.hole (h.steps.lanes j hj q hq).1, (h.steps.lanes j hj q hq).2⟩
    svOff := fun q hq ↦ ⟨Still.hole (h.steps.svOff q hq).1, (h.steps.svOff q hq).2⟩
    stepsOff := fun q hq ↦ ⟨Still.hole (h.steps.stepsOff q hq).1, (h.steps.stepsOff q hq).2⟩ }
  rows := { h.rows with }
  blks := { h.blks with }
  bytes := { h.bytes with
    reads := fun q hq ↦ ⟨Firm.hole (h.bytes.reads q hq).1, (h.bytes.reads q hq).2⟩
    srcs := fun q hq ↦ Firm.hole (h.bytes.srcs q hq) }

theorem FixPre.hole {sb : BitVec 64 → Prop} (h : F.FixPre sb) : (F.holed F.d).FixPre sb :=
  { h with
    still := fun q hq ↦ Still.hole (h.still q hq)
    vtOff := fun q hq ↦ ⟨Still.hole (h.vtOff q hq).1, (h.vtOff q hq).2⟩ }

theorem CntPre.hole {rs : BitVec 64} (h : F.CntPre rs) : (F.holed F.d).CntPre rs :=
  { h with
    rsFirm := fun q hq ↦ ⟨Still.hole (h.rsFirm q hq).1, (h.rsFirm q hq).2⟩
    cnt := fun q hq ↦ Still.hole (h.cnt q hq)
    vtOff := fun q hq ↦ ⟨Still.hole (h.vtOff q hq).1, (h.vtOff q hq).2⟩ }

omit [Kraken.Labels] in
theorem FinEntry.hole (h : F.FinEntry) : (F.holed F.d).FinEntry := { h with }

omit [Kraken.Labels] in
/-- The blocks given back are the same. -/
theorem dropped_holed {d0 : DataMem} {obl : Nat → List (BitVec 64 × Nat)} {pp b : BitVec 64} :
    ∀ j, (F.holed d0).dropped obl pp b j = F.dropped obl pp b j
  | 0 => rfl
  | j + 1 => congrArg (obl j ++ ·) (dropped_holed j)

omit [Kraken.Labels] in
theorem OutsHeap.hole {obl : Nat → List (BitVec 64 × Nat)} (h : F.OutsHeap obl) : (F.holed F.d).OutsHeap obl := { h with }

end FinG

/-- **`finish`, from its first block to the end of the outputs' drops, leaves the hole alone** (x86-64): `finish_to_drops`' end, stated at
the runtime that also owns the hole's bytes unmapped at `L567` (`holeRt rt F.d`, `F.holed F.d`; back to `rt` by `rtAt_hole`), and
`HoleKept` from `L567`.

It may stop at a capacity overflow only where the states are not few.

The premises are `finish_to_drops`' at `rt`, with the growth functions placed (`hpE`, `hpR`, `hpF`) and the C library's `malloc` and
`realloc` on `drain`'s stack in place of their contracts. -/
theorem finish_to_drops_hole [Host] {k kt kc ka kd ks kk ko kr kg kE kR kF : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop}
    {rs : BitVec 64} {obl : Nat → List (BitVec 64 × Nat)}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc)
    (hpA : NativeRustcX64.Placed Execute.RowSetAppend.code ka)
    (hpD : NativeRustcX64.Placed Execute.TraceRowsClosure0.code kd)
    (hpS : NativeRustcX64.Placed Execute.TraceRowsClosure03.code ks)
    (hpK : NativeRustcX64.Placed Execute.TraceRowsClosure02.code kk)
    (hpO : NativeRustcX64.Placed DropGlue.RunVec2.oCode ko) (hpRs : NativeRustcX64.Placed DropGlue.RowSet.rsCode kr)
    (hpG : NativeRustcX64.Placed DropGlue.Seg.sCode kg)
    (hpE : NativeRustcX64.Placed Execute.SegmentsEventGrowOne.code kE)
    (hpR : NativeRustcX64.Placed ReserveCore.code kR) (hpF : NativeRustcX64.Placed FinishGrowCore.code kF)
    (hdk : DfKept) (hd : ClaimDrains rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd) (hbud : rt.budget ≤ F.Sd)
    (hSr : F.Sd + 128 ≤ F.Sr) (hcpy : MemcpySpec F.Sm) (halloc : RustAllocSpec rt F.Sa)
    (hmalSd : MallocSpec rt F.Sd) (hreSd : ReallocSpec rt F.Sd) (htls : TlsGetAddrSpec rt F.Sap (F.tbs 0))
    (hplt : PltJmp "__tls_get_addr") (hfree : FreeSpec rt F.Sap) {Sf : Nat} (hfreeO : FreeSpec rt Sf) (hSf : Sf + 80 ≤ F.Sap)
    (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) (hpcs : F.SrcPcs) (e : F.FinEntry) (o : F.OutsHeap obl)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ FailStop (¬ F.len0 + lanesLen F.nl F.L < 2 ^ 52) st' ∨ HoleKept st.data st'.data ∧
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat)
        (m2 : DataMem) (b : BitVec 64) (σ' : RtState) (pp : BitVec 64) (m : MachineData) (σE : RtState)
        (l : Nat → BitVec 64 × Nat), (F.holed F.d).FixOut (holeRt rt F.d) σ1 l1 m1 ∧
        ((F.holed F.d).CntOut (holeRt rt F.d) σ1 l1 m1 σ2 l2 m2 b ∧ F.SameLines l2) ∧ AtR k 4690 F.R st' ∧
        (F.holed F.d).LeftOff (holeRt rt F.d) l2 m2 σ' pp m (F.dropped obl pp b F.L) F.cntW (withHole σE F.d) l st'.data.dmem ∧
        RtAt rt σE st'.data.dmem ∧
        (∀ r : RowSet, r.WF → RowSetIn F.d F.rows r.toTables →
          RowSetIn st'.data.dmem F.rows (r.append (F.readParts m2)).toTables) ∧
        ∃ (d1 dS : DataMem) (hh : VecHdr), (F.holed F.d).Here (holeRt rt F.d) σ2 l2 m2 d1 dS σ' hh pp m ∧
          (∀ b0 ∈ hh.block 200, b0 ∈ σE.live) ∧
          BytesAt st'.data.dmem hh.ptr (((F.holed F.d).C σ2 m2).at d1).BE ∧ ((F.holed F.d).C σ2 m2).StepsAl hh) st := by
  have hsd : F.Sd + 128 ≤ F.Sap := h.stack.sd
  have hmal := malloc_hole (d0 := F.d) hmalSd
  have hre := realloc_hole (d0 := F.d) hreSd
  have key := finish_to_drops (Stp := FailStop (¬ F.len0 + lanesLen F.nl F.L < 2 ^ 52)) (few := (· ≤ F.len0 + lanesLen F.nl F.L)) (F := F.holed F.d) (rt := holeRt rt F.d) hp hpT hpC hpA hpD hpS hpK hpO hpRs hpG hdk
    (claimDrains_hole hd) h208 hbud
    (reserve_core_if hpR hpF hmal hre hSr (by decide) (by decide) (by decide) (by decide) fun h _ hn ↦ Nat.lt_of_le_of_lt hn h)
    (fun j hj ↦ Nat.add_le_add_left (lanesLen_mono F.nl hj) _) hcpy (rust_alloc_hole halloc)
    (fun σ v m hm hf ↦ ((event_abort hpE hpF hmal hre hsd).stop σ v m hm hf).mono fun _ h ↦ h.imp_right .inl)
    (hmal.up (by show F.Sd ≤ F.Sap; omega))
    (fun σ v m hm hc hl ↦ (reserve_core_few hpR hpF hmal hre hsd (by decide) (by decide) (by decide) (by decide) σ v m hm hc hl).mono fun _ h ↦ h.imp_right .inl) (tls_get_addr_hole htls) hplt
    (free_hole hfree) (free_hole hfreeO) hSf (FinG.FinPre.hole h) (FinG.FixPre.hole hx) (FinG.CntPre.hole hc) hpcs
    (FinG.FinEntry.hole e) (FinG.OutsHeap.hole o) hpc hrsp hdf hmem
  refine key.mono fun st' h' ↦ h'.imp_right ?_
  rintro ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, σE, l, a1, a2, a3, a4, a5, d1, dS, hh, a6, a7, a8⟩
  obtain ⟨σ0, rfl, hrt, hn⟩ := rtAt_hole a4.rt
  rw [FinG.dropped_holed] at a4
  refine ⟨fun p hp hu ↦ hn p ⟨hp, by rw [← hmem]; exact hu⟩, σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, σ0, l, a1, a2, a3, a4, hrt, a5, d1, dS,
    hh, a6, a7, a8⟩

end

end ProverX64V3Clmul.Pool.FinishCall

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.rust_alloc_hole
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.FinPre.hole
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.FixPre.hole
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.CntPre.hole
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.finish_to_drops_hole
