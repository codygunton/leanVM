module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverX64V3Clmul.DropGlue.Contract
public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.Kit
public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.Frees
import ProverX64V3Clmul.Execute.SegRun.Top.OutHeap
import all ProverX64V3Clmul.Execute.ExecOnce.Walks8
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the run's drops on the way of `Ok(None)` and of an error (1273 to 3005)

- `rowSetDrop`: a `RowSet`'s blocks, each table's chunks before its chunks' `Vec`, as `drop_glue::<RowSet>` frees them; `rowSet_free`, `rowSet_ok`, `rowSet_reads`:
  the drop's contract holds for a `RowSet` as the run holds it;
- `rowSet_gives`, `mem_gives`: `drop_glue::<RowSet>` and `drop_glue::<Mem>` on the values in the frame, as calls;
- **`end_run`**: `bytecode_count`'s buffer, the `RowSet` and the `Mem` given back.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (MemDropAt MemDropSpec)
open ProverX64V3Clmul.Execute.SegRun (Fr inRange_addr)
open ProverX64V3Clmul.Execute.SegRun.Top (flatMap_index vec_fields vec_free)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowsAt RowSetAt rowSetBlocks rowBytes MemHdrs MemFullAt)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.DropGlue (GluePre RowSetDropSpecH RowSetOk rowSetFree rowSetReads rowsFree vecFree vecVecReads)
open ProverX64V3Clmul.KeccakGkr (eraseAll InBlocks)
open ProverX64V3Clmul.Shim.Drop (Within)

@[expose] public section

/-- The blocks of one table's `Rows`, as its drop frees them: the chunks, then the chunks' `Vec`. -/
def rowsDrop (h : RowsHdr) (size : Nat) : List Region := h.chunks.flatMap (·.block size) ++ h.outer.block 24

/-- The blocks of a `RowSet`, as its drop frees them. -/
def rowSetDrop (rh : List RowsHdr) : List Region := (rh.zip rowBytes).flatMap fun p ↦ rowsDrop p.1 p.2

/-- `cmpq $0; jle` on `run.prof`'s capacity (1283): at most `0` as a signed word. -/
def profLe : SBool :=
  .or (.not (.beq (.msb .W64 (.var 185)) (.cmp .subV .W64 (.var 185) (.lit 0)))) (.cmp .eq .W64 (.var 185) (.lit 0))

/-- **What the run left in the frame**, in the memory `d1`: `run.prof` `None`, the `RowSet` and the `Mem`. -/
structure EndRun (c : Call) (g0 : Nat → BitVec 64) (d1 : MachineData) (rh : List RowsHdr) (hm : MemHdrs)
    (y : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow) : Prop where
  prof : (g0 185).toNat = 2 ^ 64 - 1
  rows : RowSetAt d1.dmem (c.fr.base + BitVec.ofNat 64 856) rh
  mem : MemDropAt d1.dmem (c.fr.base + BitVec.ofNat 64 1496) hm y

/-- The run's blocks at `c1273`, then the rest: `bytecode_count`'s (`n0` bytes), the `RowSet`'s, the `Mem`'s. -/
def runBlk (g0 : Nat → BitVec 64) (n0 : Nat) (rh : List RowsHdr) (hm : MemHdrs)
    (y : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow) (rest : List Region) : List Region :=
  capBlock (g0 182) (g0 183, n0) ++ (rowSetDrop rh ++ (hm.blocks y ++ rest))

end

public section

/-! ## A `RowSet`'s blocks -/

/-- What one table's drop frees. -/
theorem rows_free {d : DataMem} {a : BitVec 64} {h : RowsHdr} {n : Nat} (H : RowsAt d a h n) (size : Nat) :
    rowsFree d a = (rowsDrop h size).map (·.1) := by
  obtain ⟨ho, -, -, hch⟩ := H
  obtain ⟨-, h1, h2⟩ := vec_fields ho
  unfold DropGlue.rowsFree DropGlue.vecVecFree DropGlue.arrayFree rowsDrop
  rw [h1, h2, List.map_append, List.map_flatMap, vec_free ho 24,
    flatMap_index (l := h.chunks) (f := fun j ↦ vecFree d (h.outer.ptr + BitVec.ofNat 64 (24 * j)))
      (g := fun v ↦ (v.block size).map (·.1)) fun i hi ↦ vec_free (hch i hi).2 size]

/-- The `RowSet`'s six tables with their rows' sizes. -/
theorem zip_len {rh : List RowsHdr} (hl : rh.length = 6) : (rh.zip rowBytes).length = 6 := by
  rw [List.length_zip, hl]
  rfl

/-- **What `drop_glue::<RowSet>` frees**: `rowSetDrop`'s addresses. -/
theorem rowSet_free {d : DataMem} {a : BitVec 64} {rh : List RowsHdr} (H : RowSetAt d a rh) :
    rowSetFree d a = (rowSetDrop rh).map (·.1) := by
  obtain ⟨hl, hr⟩ := H
  have h := flatMap_index (l := rh.zip rowBytes)
    (f := fun j ↦ rowsFree d (a + BitVec.ofNat 64 (32 * j)))
    (g := fun p ↦ (rowsDrop p.1 p.2).map (·.1)) fun j hj ↦ by
      obtain ⟨n, hn⟩ := hr j (by rw [zip_len hl] at hj; omega)
      rw [List.getElem_zip]
      exact rows_free hn _
  rw [zip_len hl] at h
  unfold rowSetDrop
  rw [List.map_flatMap]
  exact h

/-- Each table is within its chunks' capacity. -/
theorem rowSet_ok {d : DataMem} {a : BitVec 64} {rh : List RowsHdr} (H : RowSetAt d a rh) : RowSetOk d a :=
  fun j hj ↦ by
    obtain ⟨n, hn⟩ := H.2 j (by rw [H.1]; exact hj)
    obtain ⟨h0, -, h2⟩ := vec_fields hn.1
    unfold DropGlue.VecOk
    rw [h0, h2]
    exact hn.1.2.2.2

/-- **What the drop reads is in the blocks it frees**: the chunks' headers, in their `Vec`'s block. -/
theorem rowSet_reads {d : DataMem} {a : BitVec 64} {rh : List RowsHdr} (H : RowSetAt d a rh) :
    ∀ r ∈ rowSetReads d a, ∃ b ∈ rowSetDrop rh, Within r.1 r.2 b.1 b.2 := by
  intro r hr
  unfold rowSetReads DropGlue.fieldsReads at hr
  obtain ⟨j, hj, hr⟩ := List.mem_flatMap.mp hr
  have hr : r ∈ vecVecReads d (a + BitVec.ofNat 64 (32 * j)) := hr
  have hj6 : j < 6 := List.mem_range.mp hj
  have hjl : j < rh.length := by rw [H.1]; exact hj6
  obtain ⟨n, hn⟩ := H.2 j hjl
  obtain ⟨-, h1, h2⟩ := vec_fields hn.1
  have hle := hn.1.2.2.2
  unfold vecVecReads at hr
  rw [h1, h2] at hr
  by_cases hz : rh[j].chunks.length = 0
  · rw [ite_eq_left hz] at hr
    cases hr
  · rw [ite_eq_right hz] at hr
    obtain rfl := List.mem_singleton.mp hr
    have hc : rh[j].outer.cap ≠ 0 := fun h ↦ by
      rw [h] at hle
      exact hz (Nat.le_zero.mp hle)
    have hzl : j < (rh.zip rowBytes).length := by rw [zip_len H.1]; exact hj6
    refine ⟨(rh[j].outer.ptr, 24 * rh[j].outer.cap.toNat), List.mem_flatMap.mpr
      ⟨(rh.zip rowBytes)[j], List.getElem_mem hzl, List.mem_append_right _ ?_⟩, Nat.le_refl _, ?_⟩
    · rw [List.getElem_zip]
      show _ ∈ rh[j].outer.block 24
      unfold VecHdr.block
      rw [ite_eq_right hc]
      exact List.mem_singleton_self _
    · show rh[j].outer.ptr.toNat + 24 * rh[j].chunks.length ≤
        rh[j].outer.ptr.toNat + 24 * rh[j].outer.cap.toNat
      omega

/-- The drop's blocks are the `RowSet`'s. -/
theorem rowSetDrop_perm (rh : List RowsHdr) : (rowSetDrop rh).Perm (rowSetBlocks rh) := by
  unfold rowSetDrop rowSetBlocks
  induction rh.zip rowBytes with
  | nil => exact .refl _
  | cons p l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.Perm.append List.perm_append_comm ih

/-! ## The tests -/

/-- `run.prof` is `None`: its `free` (1286) is dead. -/
theorem profLe_none [Kraken.Labels] {E : Env} (h : (E.vars 185).toNat = 2 ^ 64 - 1) :
    profLe.eval E = true := by
  have hv : E.vars 185 = BitVec.allOnes 64 := BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_allOnes])
  show ((!((low .W64 (E.vars 185)).msb == CmpOp.subV.apply .W64 (E.vars 185) (BitVec.ofNat 64 0))) ||
    CmpOp.eq.apply .W64 (E.vars 185) (BitVec.ofNat 64 0)) = true
  rw [hv]
  decide +kernel

/-! ## The calls -/

variable [Host] {k : Nat} {c : Call} {X R : BitVec 64 → Prop} {Lr : Others} {bl' : List Region} {g0 : Nat → BitVec 64} {d1 : MachineData}

omit [Host] in
/-- A byte of a value in the frame is one that the function still needs. -/
theorem frame_kept {o n : Nat} (ho : 8 ≤ o) (hon : o + n ≤ frameSize + 8) {a : BitVec 64} (ha : InRange (c.fr.base + BitVec.ofNat 64 o) n a) :
    KeptB c R a := by
  obtain ⟨i, hi, rfl⟩ := inRange_addr ha
  refine .inl ?_
  rw [show c.fr.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i = c.fr.base + BitVec.ofNat 64 8 + BitVec.ofNat 64 (o - 8 + i) by
    rw [addr_add, addr_add]; congr 2; omega]
  exact SegWalk.inRange_of_lt _ (show o - 8 + i < frameSize by omega)

/-- **A drop glue's precondition on a value in the frame**, `n` bytes from offset `o`, that frees the blocks
`fb`. -/
theorem glue_pre (he : Entry c) (hX : XOff c X R) {σ' : RtState} {fb bl' : List Region} {d : MachineData}
    (hrt : RtX c X Lr σ' (fb ++ bl') d) (hpre : RtPre Lr.rt c.S σ' d) (hdf : d.df = false)
    (hrsp : rspOf d = c.fr.base) (hk : KeptRel (relX c X) c.m0.dmem d.dmem) {o n : Nat} (ho : 8 ≤ o)
    (hon : o + n ≤ frameSize + 8) (hn : 0 < n) (hrdi : reg d .rdi = c.fr.base + BitVec.ofNat 64 o)
    {addrs : List (BitVec 64)} (ha : fb.map (·.1) = addrs) {reads : List Region}
    (hr : ∀ r ∈ reads, ∃ b ∈ fb, Within r.1 r.2 b.1 b.2) :
    GluePre Lr.rt c.S σ' [(reg d .rdi, n)] addrs reads fb d := by
  have hfc : c.fr.Clean c.fr.base (frameSize + 8) := he.ok.frame_clean
  have hc : c.fr.Clean (c.fr.base + BitVec.ofNat 64 o) n := hfc.sub hon hn
  -- a byte of the value is one the function needs
  have hK : ∀ i < n, KeptB c R (c.fr.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ .inl (by
    rw [show c.fr.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i =
      c.fr.base + BitVec.ofNat 64 8 + BitVec.ofNat 64 (o - 8 + i) by
        rw [addr_add, addr_add]; congr 2; omega]
    exact SegWalk.inRange_of_lt _ (show o - 8 + i < frameSize by omega))
  have hobj : ∀ {P : Region → Prop}, P (c.fr.base + BitVec.ofNat 64 o, n) →
      ∀ q ∈ [(reg d .rdi, n)], P q := fun h q hq ↦ by
    rw [List.mem_singleton.mp hq, hrdi]
    exact h
  have hslot : ∀ i < n, ¬scratchRet d c.S (c.fr.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun i hi hs ↦ by
      unfold scratchRet at hs
      by_cases h : InRange (rspOf d - BitVec.ofNat 64 c.S) c.S
          (c.fr.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
      · exact (keptB_facts he hX (hK i hi)).2.1 (he.ok.scratch_out hrsp h)
      · refine (keptB_facts he hX (hK i hi)).2.2.1 ?_
        obtain ⟨h1, h2, h4, h5⟩ := stack_facts he
        rw [hrsp] at hs h
        rw [inRange_iff (by rw [h5]; omega), h5] at hs h
        rw [inRange_iff (by omega)]
        omega
  have hin : ∀ b ∈ fb, b ∈ fb ++ bl' := fun b hb ↦ List.mem_append_left _ hb
  refine ⟨hpre, by call_rule hdf, hobj ⟨fun i hi ↦ hk.getRt (fun ho ↦ (keptB_facts he hX (hK i hi)).2.2.2 (ho.imp_left .inl)) (hc.2.1 i hi), hc.1, fun i hi ↦
      ⟨fun h ↦ (keptB_facts he hX (hK i hi)).2.2.2 (hrt.own _ h), hslot i hi⟩⟩, hobj ?_, ha,
    hrt.nodup.of_append_left, fun b hb ↦ ⟨(hrt.block (hin b hb)).1, (hrt.block (hin b hb)).2.2.2.2⟩,
    fun b hb i hi ↦ ⟨hobj fun h ↦ ?_, fun h ↦ ?_⟩, hr⟩
  · intro l hl i hi h
    obtain ⟨j, hj, e⟩ : ∃ j < n, gotAddr l + BitVec.ofNat 64 i =
      c.fr.base + BitVec.ofNat 64 o + BitVec.ofNat 64 j := inRange_addr h
    refine he.ok.2.2.2.2.2 l hl i hi ?_
    rw [e, addr_add]
    exact he.ok.frame_scratch (SegWalk.inRange_of_lt _ (show o + j < frameSize + 8 by omega))
  · obtain ⟨j, hj, e⟩ : ∃ j < n, b.1 + BitVec.ofNat 64 i =
      c.fr.base + BitVec.ofNat 64 o + BitVec.ofNat 64 j := inRange_addr h
    have hs := hrt.src b (hin b hb) i hi
    rw [e] at hs
    exact (keptB_facts he hX (hK j hj)).2.2.2 hs
  · exact src_off_stack he hX (hrt.src b (hin b hb) i hi) (he.ok.scratch_sub hrsp h)

/-- **`drop_glue::<RowSet>`** on the `RowSet` at `856` of the frame's base. -/
theorem rowSet_gives (hdrop : RowSetDropSpecH Lr.rt c.S) (he : Entry c) (hX : XOff c X R) {σ' : RtState}
    {rh : List RowsHdr} {bl' : List Region} {d : MachineData}
    (hrt : RtX c X Lr σ' (rowSetDrop rh ++ bl') d) (hpre : RtPre Lr.rt c.S σ' d) (hdf : d.df = false)
    (hrsp : rspOf d = c.fr.base) (hk : KeptRel (relX c X) c.m0.dmem d.dmem)
    (hrdi : reg d .rdi = c.fr.base + BitVec.ofNat 64 856)
    (hR : RowSetAt d.dmem (c.fr.base + BitVec.ofNat 64 856) rh) :
    Gives c Lr TraceRowSetRowSet.entryLabel σ' (rowSetDrop rh) d := by
  refine ⟨_, _, hdrop σ' (rowSetDrop rh), ⟨by rw [hrdi]; exact rowSet_ok hR, ?_⟩, fun m' hq ↦ ?_⟩
  · exact glue_pre he hX hrt hpre hdf hrsp hk (o := 856) (n := 184) (by decide) (by decide) (by decide)
      hrdi (by rw [hrdi]; exact (rowSet_free hR).symm) (by rw [hrdi]; exact rowSet_reads hR)
  · obtain ⟨⟨σ'', hpost, hlive, hdf'⟩, hh⟩ := hq
    exact ⟨hdf', hh, σ'', hpost, hlive⟩

/-- **`drop_glue::<Mem>`** on the `Mem` at `1496` of the frame's base. -/
theorem mem_gives (hdrop : MemDropSpec Lr.rt c.S) (he : Entry c) (hX : XOff c X R) {σ' : RtState}
    {hm : MemHdrs} {y : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow} {bl' : List Region}
    {d : MachineData} (hrt : RtX c X Lr σ' (hm.blocks y ++ bl') d) (hpre : RtPre Lr.rt c.S σ' d)
    (hdf : d.df = false) (hrsp : rspOf d = c.fr.base) (hk : KeptRel (relX c X) c.m0.dmem d.dmem)
    (hrdi : reg d .rdi = c.fr.base + BitVec.ofNat 64 1496)
    (hM : MemDropAt d.dmem (c.fr.base + BitVec.ofNat 64 1496) hm y) :
    Gives c Lr ExecuteMemMem.entryLabel σ' (hm.blocks y) d := by
  refine ⟨_, _, hdrop σ' hm y (hm.blocks y), ⟨by rw [hrdi]; exact hM, rfl, ?_⟩, fun m' hq ↦ ?_⟩
  · exact glue_pre he hX hrt hpre hdf hrsp hk (o := 1496) (n := WalkMem.memBytes) (by decide) (by decide)
      (by decide) hrdi rfl fun r hr ↦ ⟨r, hr, Nat.le_refl _, Nat.le_refl _⟩
  · obtain ⟨⟨σ'', hpost, hlive, hdf'⟩, hh⟩ := hq
    exact ⟨hdf', hh, σ'', hpost, hlive⟩

/-! ## The steps -/

omit [Host] in
/-- The cuts of the drops, as cuts to leave from. -/
theorem dropA_run : DropA c1273 ∧ DropA c1279 ∧ DropA c1283 ∧ DropA c1287 ∧ DropA c1290 ∧ DropA c3005 ∧
    DropA c3011 ∧ DropA c3017 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **The run's drops** (1273 to 3005). -/
theorem end_run (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R)
    (hfree : FreeSpec Lr.rt c.S) (hrows : RowSetDropSpecH Lr.rt c.S) (hmem : MemDropSpec Lr.rt c.S)
    {rh : List RowsHdr} {hm : MemHdrs} {y : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow}
    (hE : EndRun c g0 d1 rh hm y) {n0 : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k c X c1273 (PX c X R Lr g0 d1 (runBlk g0 n0 rh hm y bl')) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtX k c X c3005 (PX c X R Lr g0 d1 bl') g st') st := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -, -⟩ := dropA_run
  obtain ⟨w1, w2, w3, w4, -, w6, w7, -⟩ := lim_drops
  -- `bytecode_count`'s buffer
  have s1 := vec_step he hl hX hfree a1 (a2.to rfl) (z := 182) (q := 183) hA (cnd := capZero 182)
    capZero_eval ok_c1273 ⟨w1, w2⟩ call_c1273_1
  have e1 : Eventually (step1 Host.exe) (fun st' ↦
      AtX k c X c1279 (PX c X R Lr g0 d1 (rowSetDrop rh ++ (hm.blocks y ++ bl'))) g st') st :=
    At2.walk hp hA wv1273 ⟨trivial, rfl, trivial⟩
      ⟨fun st' ⟨hm', hc, hpc⟩ ↦ .done _ (s1.1 st' hm' hc.1 hpc),
        fun st1 ⟨hm', hc, hpc⟩ ↦ s1.2 st1 hm' hc.1 hpc, trivial⟩
  refine e1.bind fun st2 hA2 ↦ ?_
  -- the `RowSet`
  have e2 : Eventually (step1 Host.exe) (fun st' ↦
      AtX k c X c1283 (PX c X R Lr g0 d1 (hm.blocks y ++ bl')) g st') st2 := by
    refine At2.walk hp hA2 wv1279 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm', _, hpc⟩ ↦ ?_, trivial⟩
    have hP1 := PX.leaf he hX a2 hA2 hm' w3
    have hrdi : reg st1.data .rdi = c.fr.base + BitVec.ofNat 64 856 := by
      rw [show reg st1.data .rdi = _ from hm'.regs .rdi _ call_c1279_0.2]
      show (c1279.envAt k g st2.data).base 0 + BitVec.ofInt 64 856 = _
      rw [(env_bases (more := []) a2.rs g st2.data).1, show g 17 = c.fr.base from hA2.fixed.base_eq.trans rfl,
        show BitVec.ofInt 64 856 = BitVec.ofNat 64 856 from rfl]
    have hR : RowSetAt st1.data.dmem (c.fr.base + BitVec.ofNat 64 856) rh :=
      WalkMem.rowSetAt_of_agree hE.rows fun a ha ↦ hP1.same a (ha.imp (frame_kept (o := 856) (n := 192) (by decide) (by decide))
        fun ⟨b, hb, hin⟩ ↦ ⟨b, List.mem_append_left _ ((rowSetDrop_perm rh).mem_iff.mpr hb), hin⟩)
    have hrsp1 := drop_rsp a2.cutX hA2 hm' call_c1279_0.1
    have hk1 : KeptRel (relX c X) c.m0.dmem st1.data.dmem := hA2.kept.trans (hm'.kept_ro hA2.wf)
    exact drop_call he hl hX a2 (a3.to rfl) (fb := rowSetDrop rh) hA2 hm' hpc rfl ok_c1279 w3 (by decide)
      call_c1279_0.1 fun _ hrt hpre ↦ rowSet_gives hrows he hX hrt hpre hP1.df hrsp1 hk1 hrdi hR
  refine e2.bind fun st3 hA3 ↦ ?_
  -- `run.prof`: `None`
  have hP3 : PX c X R Lr g0 d1 (hm.blocks y ++ bl') g st3.data := hA3.p
  have hle : profLe.eval (c1283.envAt k g st3.data) = true :=
    profLe_none ((congrArg BitVec.toNat (hP3.ghosts 185 (by decide))).trans hE.prof)
  have e3 : Eventually (step1 Host.exe) (fun st' ↦
      AtX k c X c1287 (PX c X R Lr g0 d1 (hm.blocks y ++ bl')) g st') st3 :=
    At2.walk hp hA3 wv1283 ⟨trivial, rfl, trivial⟩
      ⟨fun st' ⟨hm', _, hpc⟩ ↦ .done _ (drop_edge he hX a3 (a4.to rfl) hA3 hm' hpc ok_c1283.1 w4),
        fun _ ⟨_, hc, _⟩ ↦ absurd (hle.symm.trans hc.1) (by decide), trivial⟩
  refine e3.bind fun st4 hA4 ↦ ?_
  -- the `Mem`
  have e4 : Eventually (step1 Host.exe) (fun st' ↦
      AtX k c X c1290 (PX c X R Lr g0 d1 bl') g st') st4 := by
    refine At2.walk hp hA4 wv1287 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm', _, hpc⟩ ↦ ?_, trivial⟩
    have hP1 := PX.leaf he hX a4 hA4 hm' w6
    have hrdi : reg st1.data .rdi = c.fr.base + BitVec.ofNat 64 1496 := by
      rw [show reg st1.data .rdi = _ from hm'.regs .rdi _ call_c1287_0.2]
      show (c1287.envAt k g st4.data).base 0 + BitVec.ofInt 64 1496 = _
      rw [(env_bases (more := []) a4.rs g st4.data).1, show g 17 = c.fr.base from hA4.fixed.base_eq.trans rfl,
        show BitVec.ofInt 64 1496 = BitVec.ofNat 64 1496 from rfl]
    have hM : MemDropAt st1.data.dmem (c.fr.base + BitVec.ofNat 64 1496) hm y :=
      hE.mem.imp fun _ h ↦ ⟨h.1, fun a ha ↦ (hP1.same a (ha.imp (frame_kept (o := 1496) (n := 768) (by decide) (by decide))
        fun ⟨b, hb, hin⟩ ↦ ⟨b, List.mem_append_left _ hb, hin⟩)).trans (h.2 a ha)⟩
    have hrsp1 := drop_rsp a4.cutX hA4 hm' call_c1287_0.1
    have hk1 : KeptRel (relX c X) c.m0.dmem st1.data.dmem := hA4.kept.trans (hm'.kept_ro hA4.wf)
    exact drop_call he hl hX a4 (a5.to rfl) (fb := hm.blocks y) hA4 hm' hpc rfl ok_c1287 w6 (by decide)
      call_c1287_0.1 fun _ hrt hpre ↦ mem_gives hmem he hX hrt hpre hP1.df hrsp1 hk1 hrdi hM
  refine e4.bind fun st5 hA5 ↦ ?_
  -- the join
  exact At2.walk hp hA5 wv1290 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm', _, hpc⟩ ↦ .done _ (drop_edge he hX a5 (a6.to rfl) hA5 hm' hpc ok_c1290 w7), trivial⟩

#guard_axioms end_run

end

end ProverX64V3Clmul.Execute.ExecOnce
