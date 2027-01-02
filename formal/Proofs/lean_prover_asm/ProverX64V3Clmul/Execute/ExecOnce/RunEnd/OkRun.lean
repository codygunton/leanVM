module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.OkDrops
import ProverX64V3Clmul.Execute.WalkMem.CellStore
import ProverAsm.Heavy
import ProverAsm.Model.Shim.Stack

/-!
# `execute_once` (x86-64): from the run's end to the return, a run that ended (1320 to 3023)

- `EndObjs`: the `Mem` and the `Run` in memory at the run's end, in the terms of `WalkMem.runAt_of`;
- `endBlk`: the function's heap blocks there, in the order of the drops;
- **`ok_run`**: the function returns, the result holds `runExec` as `Contract.Prove.RunAt` says it, and the blocks that are
  still the function's are the result's and `keep`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.WalkMem (OkMoved MemHdrs MemFullAt RowsHdr RowSetForm RowSetHolds okBlocks runExec runAt_of pageRegs
  pageBytes stepRows)
open ProverX64V3Clmul.Execute.SegRun (linkBucket pageCells cellBytes)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (lview lb tblk shape_of block_eq)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove (runBlocks)

@[expose] public section

/-- **The `Mem` and the `Run` at the run's end**: the memory `y` in the blocks `hm`, the run `r` with the streams' buffer `hs`
and the counts' `hc`, no profile, the steps `es`' rows in the shape `rh`; the counts' buffer aligned. -/
structure EndObjs (c : Call) (d : DataMem) (hm : MemHdrs) (y : Mem GPow) (hs : VecHdr) (ent : Nat → BitVec 64 × Nat)
    (hc : VecHdr) (pcs : Nat) (r : ProverAsm.Model.Execute.Run) (rh : List RowsHdr) (es : List Emit) : Prop where
  full : MemFullAt d (memA c) hm y
  run : SegRun.RunAt d (runA c) hs ent hc pcs r
  prof : WordAt d (runA c + 240#64) 8 (2 ^ 64 - 1)
  rows : RowSetHolds d (runA c + 48#64) rh fun j ↦ stepRows j [] es
  form : RowSetForm rh
  counts : hc.ptr ≠ 0 ∧ hc.ptr.toNat % 4 = 0

/-- **The function's blocks at the run's end**, in the drops' order: the streams', the links' `Vec`s and table, the g-power
table's, the plan's, then the result's and `keep`. -/
def endBlk (hm : MemHdrs) (y : Mem GPow) (hs : VecHdr) (g0 : Nat → BitVec 64) (n1 n2 n3 : Nat) (rh : List RowsHdr)
    (hc : VecHdr) (keep : List Region) : List Region :=
  hs.block 40 ++ (hm.lv ++ (ProverAsm.Runtime.HashTable.block 32 hm.ctrl hm.t.mask ++
    (hm.gh.blocks y.g ++ planBlk g0 n1 n2 n3 (okBlocks hm y.pages rh hc ++ keep))))

/-- One past the greatest access count. -/
def cntMax (y : Mem GPow) (r : ProverAsm.Model.Execute.Run) (pcs : Nat) : Nat := max y.counts (pm r.bytecodeCount pcs) + 1

/-- **`execute_once` has returned `Some(run)`**: the callee's clauses against the entry (`saved`, `same`), the result's 296 bytes and
the blocks `okBlocks` the run `runExec` as the caller reads it (`run`, `blocks`), those blocks and `keep` the function's; `keep`,
the caller's `Vec` and `R` as at the run's end `d1`. -/
structure OkRet [Host] (Block : Type) (c : Call) (X R : BitVec 64 → Prop) (Lr : Others) (keep : List Region) (hm : MemHdrs)
    (y : Mem GPow) (r : ProverAsm.Model.Execute.Run) (pcs : Nat) (rh : List RowsHdr) (hc : VecHdr) (es : List Emit)
    (d1 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = retOf c.m0
  rsp : rspOf st.data = rspOf c.m0 + 8#64
  saved : SavedRel (relX c X) c.m0 st.data
  same : SameOutside c.m0.dmem st.data.dmem fun a ↦
    (InRange c.fr.base frameSize a ∨ InRange c.res 296 a ∨ InRange c.vec 24 a) ∨ c.fr.Heapish a ∨ (c.fr.Out a ∨ X a) ∨ Unm c.m0 a
  df : st.data.df = false
  rt : ∃ σ', RtX c X Lr σ' (okBlocks hm y.pages rh hc ++ keep) st.data
  run : ProverAsm.Contract.Prove.RunAt st.data.dmem c.res
    (runExec (Block := Block) y r.steps pcs r.bytecodeCount (cntMax y r pcs) es) hm.runPtrs
  blocks : runBlocks st.data.dmem c.res (runExec (Block := Block) y r.steps pcs r.bytecodeCount (cntMax y r pcs) es) hm.runPtrs =
    okBlocks hm y.pages rh hc
  kept : ∀ a, InRange c.vec 24 a ∨ R a ∨ InRegions keep a → st.data.dmem.get? a = d1.dmem.get? a

end

public section

variable [Host] {k : Nat} {c : Call} {X R : BitVec 64 → Prop} {Lr : Others} {g0 g : Nat → BitVec 64}
  {d1 : MachineData} {st : MachineState} {hm : MemHdrs} {y : Mem GPow} {hs : VecHdr} {ent : Nat → BitVec 64 × Nat}
  {hc : VecHdr} {pcs : Nat} {r : ProverAsm.Model.Execute.Run} {rh : List RowsHdr} {es : List Emit} {n1 n2 n3 : Nat}
  {keep : List Region} {σ1 : RtState}

/-- **`execute_once` after a run that ended**: from 1320 it returns; the result's 296 bytes and the blocks `okBlocks` are the run
`runExec` as the caller reads it (`Contract.Prove.RunAt`, `runBlocks`); the function's blocks are those and `keep`, and `keep`,
the caller's `Vec` and `R` are as at the run's end `d1`. -/
theorem ok_run {Block : Type} (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R)
    (hfree : FreeSpec Lr.rt c.S) (hO : EndObjs c d1.dmem hm y hs ent hc pcs r rh es) (hW : RunWds c g0 d1.dmem)
    (h1 : RtX c X Lr σ1 (endBlk hm y hs g0 n1 n2 n3 rh hc keep) d1)
    (hA : AtX k c X c1320 (PG c X Lr (KRun c R) g0 d1 (endBlk hm y hs g0 n1 n2 n3 rh hc keep)) g st) :
    Eventually (step1 Host.exe) (OkRet Block c X R Lr keep hm y r pcs rh hc es d1) st := by
  have hF := hO.full
  have hR := hO.run
  have mok : ∀ b ∈ okBlocks hm y.pages rh hc ++ keep, b ∈ endBlk hm y hs g0 n1 n2 n3 rh hc keep := fun b hb ↦ by
    simp only [endBlk, planBlk, List.mem_append] at hb ⊢
    tauto
  have mk : ∀ b ∈ okBlocks hm y.pages rh hc, b ∈ endBlk hm y hs g0 n1 n2 n3 rh hc keep := fun b hb ↦
    mok b (List.mem_append_left _ hb)
  have hpg : (pageRegs hm.pg y.pages).Sublist (endBlk hm y hs g0 n1 n2 n3 rh hc keep) := by
    unfold endBlk planBlk okBlocks
    simp only [List.append_assoc]
    repeat first
      | exact List.sublist_append_left _ _
      | refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
  have hu := used_le h1 hF hpg
  have hC := ctH_of (bl := endBlk hm y hs g0 n1 n2 n3 rh hc keep) hR hW fun b hb ↦ by
    have : b ∈ endBlk hm y hs g0 n1 n2 n3 rh hc keep := mk b (List.mem_append_right _ (List.mem_append_right _ hb))
    exact ⟨this, Nat.lt_trans (h1.blk this).2.2.1 (by decide)⟩
  have h185 : g0 185 = BitVec.ofNat 64 18446744073709551615 := (endRunW hW (o := 240) (j := 185) (by decide)).eq hO.prof
  have hmlt : hm.t.mask < 2 ^ 64 := by
    have := hF.mem.links.hdr.mask
    exact this.2 ▸ ProverAsm.Runtime.wordOf_lt_pow _ _ 8
  obtain ⟨lvh, hL⟩ := lkH_of hF hW hmlt
  have hbc : ∀ i < pcs, r.bytecodeCount i < 2 ^ 32 := fun i hi ↦ (hR.count i hi).2 ▸ ProverAsm.Runtime.wordOf_lt_pow _ _ 4
  have hpm : pm r.bytecodeCount pcs < 2 ^ 32 := pm_lt (by decide) hbc
  have hct := hF.mem.counts
  have hct32 : y.counts < 2 ^ 32 := hct.2 ▸ ProverAsm.Runtime.wordOf_lt_pow _ _ 4
  -- the greatest count, then the result
  refine (max_run hp he hl hX hC h185 hA).bind fun st1 h ↦ ?_
  obtain ⟨g1, hA1, h275⟩ := h
  have hP1 := hA1.p
  refine (ok_write hp he hX h185 hA1).bind fun st2 h ↦ ?_
  obtain ⟨g2, hA2, hres, hgh, h276, h277, hsame⟩ := h
  have e232 : (g1 232).toNat % 2 ^ 32 = y.counts := by
    rw [hP1.ghosts 232 (by decide)]
    have hw := (endMemW hW (o := 760) (j := 232) (by decide)).word
    have h4 := hct.2
    have h8 := hw.2
    rw [← h8, ← h4]
    exact WalkMem.wordOf_eight_mod _ _
  have e231 : g1 231 = BitVec.ofNat 64 y.used :=
    (hP1.ghosts 231 (by decide)).trans ((endMemW hW (o := 736) (j := 231) (by decide)).eq hF.mem.used)
  have h276' : g2 276 = BitVec.ofNat 64 (cntMax y r pcs) := h276.trans (cntMax_eval (E := c2854.envAt k g1 st1.data) e232 h275 hpm)
  have h277' : g2 277 = BitVec.ofNat 64 y.used.nextPowerOfTwo := h277.trans (npoU_eval (E := c2854.envAt k g1 st1.data) e231 hu)
  have hmv : ∀ {d' : DataMem}, (∀ a, InRange c.res 296 a → d'.get? a = st2.data.dmem.get? a) →
      OkMoved d1.dmem d' c.res (memA c) (runA c) y.used.nextPowerOfTwo (cntMax y r pcs) r.steps y.used := fun hd ↦ by
    refine ok_moved hW (fun q hq i hi ↦ ?_) hgh h276' (by unfold cntMax; omega) h277' ?_ hR.steps hF.mem.used
    · refine (hd _ ?_).trans (hres q hq i hi)
      rw [addr_add]
      refine inRange_off0 ?_
      have : ∀ q ∈ resW, q.1 + 8 ≤ 296 := by decide
      have := this q hq
      omega
    · refine Nat.lt_of_le_of_lt (Nat.nextPowerOfTwo_le hu (ProverAsm.Model.Shim.isPowerOfTwo_two_pow 63)) (by decide)
  -- the drops
  have hA3 : AtX k c X c2916 (PX c X R Lr g0 st2.data (capBlock (g0 180) (g0 181, 40 * hs.cap.toNat) ++
      (hm.lv ++ (ProverAsm.Runtime.HashTable.block 32 hm.ctrl hm.t.mask ++ (hm.gh.blocks y.g ++
        planBlk g0 n1 n2 n3 (okBlocks hm y.pages rh hc ++ keep)))))) g2 st2 := by
    rw [capBlock_hdr ((endRunW hW (o := 0) (j := 180) (by decide)).eqv (by rw [BitVec.add_zero]; exact hR.streams.1))
      ((endRunW hW (o := 8) (j := 181) (by decide)).eqv hR.streams.2.1)]
    exact hA2
  refine (end_streams hp he hl hX hfree hA3).bind fun st3 hA3 ↦ ?_
  have hL2 : LkH hm lvh g0 st2.data.dmem := by
    refine hL.move fun a ha ↦ hsame a (.inr ?_)
    obtain ⟨b, hb, hi⟩ := ha
    exact ⟨b, by simp only [endBlk, List.mem_append]; exact .inr (.inr (.inl hb)), hi⟩
  refine (end_links hp he hl hX hfree hL2 hA3).bind fun st4 h ↦ ?_
  obtain ⟨g4, hA4⟩ := h
  rw [gpowBlk_of hF hW fun b hb ↦ (h1.blk (by simp only [endBlk, List.mem_append]; exact .inr (.inr (.inr (.inl hb))))).2.2.2]
    at hA4
  refine (end_gpow hp he hl hX hfree hA4).bind fun st5 hA5 ↦ ?_
  refine (end_plan hp he hl hX hfree hA5).bind fun st6 hA6 ↦ ?_
  refine (once_ret hp he hX hA6).mono fun st' h ↦ ?_
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h
  have hres' : ∀ a, InRange c.res 296 a → st'.data.dmem.get? a = st2.data.dmem.get? a := fun a ha ↦ e7 a (.inl ha)
  have hblk : ∀ a, InRegions (okBlocks hm y.pages rh hc ++ keep) a → st'.data.dmem.get? a = d1.dmem.get? a := fun a ha ↦ by
    refine (e7 a (.inr (.inr (.inr ha)))).trans (hsame a (.inr ?_))
    obtain ⟨b, hb, hi⟩ := ha
    exact ⟨b, mok b hb, hi⟩
  obtain ⟨q1, q2⟩ := runAt_of (Block := Block) hF hR hO.rows hO.form hO.counts (fun b hb ↦ (h1.blk (mk b hb)).1)
    h1.at'.2.1.2.2 (hmv hres') fun q hq ↦ hblk q (by
      obtain ⟨b, hb, hi⟩ := hq
      exact ⟨b, List.mem_append_left _ hb, hi⟩)
  refine ⟨e1, e2, e3, e4, e5, e6, q1, q2, fun a ha ↦ ?_⟩
  rcases ha with ha | ha | ha
  · exact (e7 a (.inr (.inl ha))).trans (hsame a (.inl (.inr (.inl ha))))
  · exact (e7 a (.inr (.inr (.inl ha)))).trans (hsame a (.inl (.inr (.inr ha))))
  · obtain ⟨b, hb, hi⟩ := ha
    exact hblk a ⟨b, List.mem_append_right _ hb, hi⟩

#guard_axioms ok_run

end

end ProverX64V3Clmul.Execute.ExecOnce
