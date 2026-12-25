module

public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.SegRun.Top.LinesOff
public import ProverX64V3Clmul.Execute.SegRun.Top.FinApp
public import ProverX64V3Clmul.Pool.FinishCall.AtSite
public import ProverX64V3Clmul.Pool.FinishCall.Finish
import ProverAsm.Heavy

/-!
# `segments::run` at `finish` (x86-64): `AtFin` to `finish_spec`

At the cut `AtFin` (directive `3625`, `.LBB485_567`, asm line 198287 of the pin), `finish`'s
precondition `FinishPre` is assembled by `FinishCall.finishPre_of` from:

- the cut's facts `SegRun.AtCut` (`AtFin.cut`): `HeadPre`, `FixOuts`, and from `FixOuts.outLow`
  the bound `L < 2 ^ 55`;
- the runtime's state (`RtAt`, from `Sofar.rtPre`);
- the frame (`FrameSite`, `AtFin.frameSite`): `finish`'s stack `finS` is `segments::run`'s callees'
  stack below its frame, the call's own stack (`scratchRet`, `stk_iff`), from `Sofar.rtPre` and
  `Sofar.stackLive`; with the entry's RSP `8` past a multiple of `16` (`SegRunPre.align`) and the
  fixups' job's chain (the frame's `[704, 1048)`, which the job's walk reads) below `2 ^ 63`
  (`FixupsInv.low`; `hchain`, explicit: no existing fact bounds the stack's addresses);
- the frame's words (`AtFin.slots`, `HeadSlots`): `steps` at `272` (`la`), the run's state at `120`
  (`ra`), the `RowSet` at `992` (`ra + 48`) and the pair mask at `984`; the outputs' end at `104`
  (`AtFin.wEnd`, `AtFin.model`'s words at `24`, `16` and `104`);
- the run's counts (`AtFin.runCounts`, `ObjsHeld`'s `RunAt.counts`): the `Vec` at `ra + 24`, its
  pointer `tot` and length `P`;
- `steps`' header (`AtFin.lanesHdr`, from `ObjsHeld`);
- `finish`'s read-only objects (`AtFin.finEnv`) and its vtables' slots in no live block
  (`AtFin.slotsOffLive`), carried from the entry's `SegRunPre` (`segRo`: the regions in no live
  block at the entry);
- the pool's memory in its own live blocks, none of the run's blocks (`PoolBlks`, which gives
  `RowSet::append`'s `poolBlk`, `AtFin.appPool`): `AtFin.poolBlks`, the blocks live by `PoolSite`'s
  `poolLive`, none of the run's holding a byte the pool's environment reads (`Sofar.fresh`), the
  pool's memory among those bytes (`hEr`, explicit);
- the dispatching thread's pool environment (`PoolSite`) and the rest by dispatch (`FixRest`,
  `CntRest`, `FinRest`): explicit hypotheses.

**The pair mask.** The prologue stores `2 ^ 55 - 2` at `R + 984` (asm lines 194641-194643:
`movabsq $36028797018963952, %rax; leaq 14(%rax), %rax; movq %rax, 984(%rsp)`; template
`Serial.headW`'s `⟨0, 992, 8, .lit 36028797018963966⟩`, `Top/Serial/Base.lean`, carried as
`HeadSlots.mask` to every cut); no other instruction of `segments::run` writes it. `finish` reads it
in its parts (asm lines 199318-199319, `.LBB485_743`: `movq 16(%rsp), %rcx; andq 984(%rsp), %rcx`,
`FinishCall.tA_S`), where `L & (2 ^ 55 - 2) = 2 (L / 2)` for `L < 2 ^ 55` (`FinishCall.and_mask55`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Pool.FinishCall (FinishPre FinishPost FrameSite FinishRoSite AppRo FixRest CntRest FinRest
  StepsSite StepsApart OutsSite QuietBase AppBs stepsBytes bytesAt_stepsBytes stepsBytes_length finishPre_of finish_spec)
open ProverX64V3Clmul.Runtime (PoolSite TlsLayout SlotsOffLive)
open ProverX64V3Clmul.Hints (GPowHdr OffTable TableMem)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame SegRunPre FinishRoAt AppendRoAt segRunRoRegions
  appendRoRegions mem_appendRoRegions_vt mem_appendRoRegions_tls segRunRoRegions_of_append)
open ProverX64V3Clmul.Trace.Append (Tbl)

@[expose] public section

section
variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr}
  {st : MachineState}

/-- **`steps`' header at `AtFin`**: the Keccak steps' `Vec` at `la` (`ObjsHeld`). -/
theorem AtFin.lanesHdr (h : AtFin c s t yp p n es' bl own σ tb st) :
    ∃ h0 len0, VecHdrAt st.data.dmem c.la h0 len0 := by
  obtain ⟨_, _, _, _, _, -, -, -, -, hobj, -⟩ := h.model
  obtain ⟨_, _, _, _, _, _, hk, -, -, -, -, -, hv, -⟩ := hobj
  exact ⟨hk, _, hv⟩

/-- `finish`'s stack for its calls: `segments::run`'s callees' (`walk::<Mem>`'s frame and `S`),
below its frame. -/
abbrev finS (c : Ctx) : Nat := c.S + WalkMem.walkFrame

omit [Host] in
private theorem sub_ofNat_toNat {x : BitVec 64} {k : Nat} (hk : k ≤ x.toNat) :
    (x - BitVec.ofNat 64 k).toNat = x.toNat - k := by
  have := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  omega

omit [Host] in
/-- The stack below RSP `x`, its `k` bytes and the return address, does not wrap. -/
private theorem stack_noWrap {x k : Nat} (h1 : k ≤ x) (h2 : x + 8 ≤ 2 ^ 64) :
    x - k + (k + 8) ≤ 2 ^ 64 := by
  omega

omit [Host] in
/-- The base of `finish`'s stack, `2440 + finS + 8` below the entry's RSP, is `segments::run`'s. -/
private theorem frame_base {f g S w : Nat} (h1 : f = S + w) (h2 : g = 2448 + w) :
    2440 + (f + 8) = S + g := by
  subst h1 h2
  omega

omit [Host] in
/-- `finish`'s stack and frame, `finS + 2456` bytes, are `segments::run`'s stack and return address. -/
private theorem frame_len {f g S w : Nat} (h1 : f = S + w) (h2 : g = 2448 + w) :
    f + 2456 = S + g + 8 := by
  subst h1 h2
  omega

/-- **`finish`'s stack is the call's own** (`scratchRet` of `segments::run`'s stack). -/
theorem stk_iff (c : Ctx) (d : DataMem) (q : BitVec 64) :
    Pool.FinishCall.stk c.R (finS c) q ↔ scratchRet (c.virt d) (c.S + segRunFrame) q := by
  have h1 : finS c = c.S + WalkMem.walkFrame := rfl
  have h2 : segRunFrame = 2448 + WalkMem.walkFrame := rfl
  have e : c.R - BitVec.ofNat 64 (finS c + 8) =
      rspOf (c.virt d) - BitVec.ofNat 64 (c.S + segRunFrame) := by
    show rspOf c.m0 - 2440#64 - BitVec.ofNat 64 (finS c + 8) =
      rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)
    rw [BitVec.sub_sub, ← BitVec.ofNat_add, frame_base h1 h2]
  unfold Pool.FinishCall.stk scratchRet
  rw [e, frame_len h1 h2]

/-- **The outputs' end at `AtFin`** (`R + 104`): the outputs' `Vec` (`AtFin.model`: base at `24`,
length at `16`, end at `104`) is the cut's (`HeadPre`: `base`, `L`). -/
theorem AtFin.wEnd (h : AtFin c s t yp p n es' bl own σ tb st) {it base : BitVec 64} {L T : Nat}
    (hh : Pool.FinishCall.HeadPre c.R it base L T st.data.dmem) :
    WordAt st.data.dmem (c.R + 104#64) 8 (base + BitVec.ofNat 64 (584 * L)).toNat := by
  obtain ⟨_, gs, _, ob, _, -, -, -, -, -, -, -, -, h24, h104, h16, -⟩ := h.model
  have eL : L = gs.length := hh.wL.2.symm.trans h16.2
  have eb : base = ob := BitVec.eq_of_toNat_eq (hh.wBase.2.symm.trans h24.2)
  rw [eL, eb]
  exact h104

/-- **The run's counts at `AtFin`**: the `Run`'s `bytecode_count` `Vec` at `ra + 24`
(`ObjsHeld`'s `RunAt.counts`). -/
theorem AtFin.runCounts (h : AtFin c s t yp p n es' bl own σ tb st) :
    ∃ hc P, VecHdrAt st.data.dmem (c.ra + 24#64) hc P := by
  obtain ⟨_, _, _, _, _, -, -, -, -, hobj, -⟩ := h.model
  obtain ⟨_, _, _, hc, pcs, _, _, -, hr, -⟩ := hobj
  exact ⟨hc, pcs, hr.counts⟩

/-- **`steps`' block at `AtFin`** (`ObjsHeld`'s `Vec<Lanes>` at `la`, its block among the live
blocks `bl` (`Sofar.swap`), mapped and not wrapping (`Sofar.apart`)), its bytes `stepsBytes`. -/
theorem AtFin.steps (h : AtFin c s t yp p n es' bl own σ tb st) :
    ∃ h0 len0, VecHdrAt st.data.dmem c.la h0 len0 ∧
      StepsSite σ st.data.dmem h0 len0 (stepsBytes st.data.dmem h0.ptr (200 * len0)) := by
  obtain ⟨_, _, w, _, _, -, -, -, -, hobj, -⟩ := h.model
  obtain ⟨_, _, _, _, _, _, hk, -, -, -, -, -, hv, -, hbl, -⟩ := hobj
  have so := h.base.sofar
  have hlive : ∀ b ∈ hk.block 200, b ∈ σ.live := fun b hb ↦
    (so.swap b).2 (Or.inr (List.mem_append_left _ (List.mem_append_left _
      (by rw [hbl]; exact List.mem_append_right _ hb))))
  have hmap := fun (b : Region) (hb : b ∈ hk.block 200) ↦ so.apart.2.2 b (hlive b hb)
  have hle : w.2.2.size ≤ hk.cap.toNat := hv.2.2.2
  have hcases : hk.cap = 0 ∨ (hk.ptr, 200 * hk.cap.toNat) ∈ hk.block 200 := by
    by_cases hc0 : hk.cap = 0
    · exact .inl hc0
    · exact .inr (Pool.FinishCall.mem_vecBlock 200 hc0)
  refine ⟨hk, _, hv, ⟨?_, bytesAt_stepsBytes ?_, stepsBytes_length _ _ _,
    fun b hb ↦ ⟨hlive b hb, (hmap b hb).1, (hmap b hb).2.1⟩, fun b hb ↦ (hmap b hb).2.2.2.2.1⟩⟩
  · rcases hcases with hc0 | hm
    · simp [hc0]
    · exact (hmap _ hm).2.2.2.1
  · rcases hcases with hc0 | hm
    · have : hk.cap.toNat = 0 := by simp [hc0]
      intro i hi
      omega
    · intro i hi
      exact (hmap _ hm).1 i (by omega)

omit [Host] in
/-- Two `Vec` headers at one place are one. -/
private theorem vecHdr_eq {d : DataMem} {a : BitVec 64} {h h' : VecHdr} {n n' : Nat}
    (hv : VecHdrAt d a h n) (hv' : VecHdrAt d a h' n') : h = h' := by
  obtain ⟨c1, p1⟩ := h
  obtain ⟨c2, p2⟩ := h'
  have e1 : c1 = c2 := BitVec.eq_of_toNat_eq (hv.1.2.symm.trans hv'.1.2)
  have e2 : p1 = p2 := BitVec.eq_of_toNat_eq (hv.2.1.2.symm.trans hv'.2.1.2)
  rw [e1, e2]

omit [Host] in
/-- A byte of `n` bytes from `a` is none of `k` bytes from `b` apart from them. -/
private theorem not_inRange_of_apart {a b q : BitVec 64} {n k : Nat} (h : Apart a n b k)
    (ha : NoWrap a n) (hb : NoWrap b k) (hq : InRange a n q) : ¬ InRange b k q := by
  have e : a + BitVec.ofNat 64 (q - a).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have h1 := NativeRustcX64.Apart.not_inRange (i := (q - a).toNat) h ha hb hq
  rwa [e] at h1

/-- **`steps`' header and block apart at `AtFin`** (`StepsApart`): the header `la` is one of the
objects, `steps`' block one of the call's blocks `bl` (`ObjsHeld`, its header the one at `la`), the
outputs `(base, 584 L)` one of `own` (`AtFin.model`, `base` and `L` the cut's); the frame, the
objects, `bl` and `own` do not wrap and are pairwise apart (`AtFin.objs`); the objects are bytes the
call writes itself, none of the GOT slots (`Sofar.wOk`). -/
theorem AtFin.stepsApart (h : AtFin c s t yp p n es' bl own σ tb st) {it base : BitVec 64}
    {L T : Nat} {h0 : VecHdr} {len0 : Nat} (hh : Pool.FinishCall.HeadPre c.R it base L T st.data.dmem)
    (hhdr : VecHdrAt st.data.dmem c.la h0 len0) : StepsApart c.la h0 base L := by
  obtain ⟨_, gs, _, ob, _, -, -, -, -, hobj, -, hown, -, h24, -, h16, -⟩ := h.model
  obtain ⟨_, _, _, _, _, _, hk, -, -, -, -, -, hv, -, hbl, -⟩ := hobj
  have eL : L = gs.length := hh.wL.2.symm.trans h16.2
  have eb : base = ob := BitVec.eq_of_toNat_eq (hh.wBase.2.symm.trans h24.2)
  have e0 : h0 = hk := vecHdr_eq hhdr hv
  have hob : (base, 584 * L) ∈ own := by
    rw [eb, eL]
    exact hown
  have hsb : ∀ b ∈ h0.block 200, b ∈ bl := fun b hb ↦ by
    rw [hbl]
    rw [e0] at hb
    exact List.mem_append_right _ hb
  -- `AtFin.objs`' list is `(objs ++ bl) ++ own`.
  obtain ⟨hnw, hpw⟩ := h.objs.1
  obtain ⟨hp1, -, hxo⟩ := List.pairwise_append.1 hpw
  obtain ⟨-, -, hx⟩ := List.pairwise_append.1 hp1
  have hla : (c.la, 24) ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, WalkMem.memBytes),
      (c.ra, runBytes), (c.la, 24)] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  have nla : NoWrap c.la 24 := hnw _ (List.mem_append_left _ (List.mem_append_left _ hla))
  have nob : NoWrap base (584 * L) := hnw _ (List.mem_append_right _ hob)
  have nbl : ∀ b ∈ bl, NoWrap b.1 b.2 := fun b hb ↦
    hnw b (List.mem_append_left _ (List.mem_append_right _ hb))
  have hbo : ∀ b ∈ bl, Apart b.1 b.2 base (584 * L) := fun b hb ↦
    hxo b (List.mem_append_right _ hb) _ hob
  have aob : Apart base (584 * L) c.la 24 :=
    Or.symm (hxo _ (List.mem_append_left _ hla) _ hob)
  refine ⟨nla, fun l hl i hi hin ↦ ?_, fun q hq hin' ↦ ?_, fun q hq ↦ ⟨?_, ?_⟩⟩
  · have hobj : (c.la, 24) ∈ objRegions c :=
      show (c.la, 24) ∈ [(c.res, walkResBytes), (c.ma, WalkMem.memBytes), (c.ra, runBytes), (c.la, 24)] from
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact (h.base.sofar.wOk _ (Or.inr ⟨(c.la, 24), List.mem_append_left _ hobj, hin⟩)).2.2.2.1 l hl
      i hi rfl
  · obtain ⟨b, hb, hin⟩ := hin'
    exact not_inRange_of_apart (hx _ hla b (hsb b hb)) nla (nbl b (hsb b hb)) hq hin
  · exact not_inRange_of_apart aob nob nla hq
  · rintro ⟨b, hb, hin⟩
    exact not_inRange_of_apart (Or.symm (hbo b (hsb b hb))) nob (nbl b (hsb b hb)) hq hin

/-- **`steps`' block is no worker's line at `AtFin`**: it is one of the call's blocks `bl`
(`ObjsHeld`, its header the one at `la`), of a byte or more (live, `LiveMapped`), and no block of
`bl ++ own` is a line (`LinesOffLv`). -/
theorem AtFin.blkLine (h : AtFin c s t yp p n es' bl own σ tb st) {h0 : VecHdr} {len0 : Nat}
    {lines : Nat → BitVec 64 × Nat} (hhdr : VecHdrAt st.data.dmem c.la h0 len0)
    (hlo : LinesOffLv c.threads lines (bl ++ own)) :
    ∀ b ∈ h0.block 200, ∀ i < c.threads, b ≠ lineBlock (lines i) := by
  obtain ⟨_, _, _, _, _, -, -, -, -, hobj, -⟩ := h.model
  obtain ⟨_, _, _, _, _, _, hk, -, -, -, -, -, hv, -, hbl, -⟩ := hobj
  have e0 : h0 = hk := vecHdr_eq hhdr hv
  intro b hb
  have hlv : b ∈ bl ++ own := List.mem_append_left _ (by
    rw [hbl]
    rw [e0] at hb
    exact List.mem_append_right _ hb)
  have hpos : 0 < b.2 := (h.base.sofar.apart.2.2 b (h.base.sofar.live_of_lv hlv)).2.2.2.2.1
  exact hlo b hlv hpos

/-- **A block of `own` at `AtFin`**: not wrapping, apart from `steps`' header (`la`) and block
(`AtFin.objs`: the objects, `bl` and `own` pairwise apart; `steps`' block one of `bl`, `ObjsHeld`). -/
theorem AtFin.ownSep (h : AtFin c s t yp p n es' bl own σ tb st) {h0 : VecHdr} {len0 : Nat}
    (hhdr : VecHdrAt st.data.dmem c.la h0 len0) {r : Region} (hr : r ∈ own) :
    NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ InRange c.la 24 q ∧ ¬ InRegions (h0.block 200) q := by
  obtain ⟨_, _, _, _, _, -, -, -, -, hobj, -⟩ := h.model
  obtain ⟨_, _, _, _, _, _, hk, -, -, -, -, -, hv, -, hbl, -⟩ := hobj
  have e0 : h0 = hk := vecHdr_eq hhdr hv
  have hsb : ∀ b ∈ h0.block 200, b ∈ bl := fun b hb ↦ by
    rw [hbl]
    rw [e0] at hb
    exact List.mem_append_right _ hb
  -- `AtFin.objs`' list is `(objs ++ bl) ++ own`.
  obtain ⟨hnw, hpw⟩ := h.objs.1
  obtain ⟨-, -, hxo⟩ := List.pairwise_append.1 hpw
  have hla : (c.la, 24) ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, WalkMem.memBytes),
      (c.ra, runBytes), (c.la, 24)] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  have nr : NoWrap r.1 r.2 := hnw _ (List.mem_append_right _ hr)
  have nla : NoWrap c.la 24 := hnw _ (List.mem_append_left _ (List.mem_append_left _ hla))
  refine ⟨nr, fun q hq ↦ ⟨not_inRange_of_apart (Or.symm (hxo _ (List.mem_append_left _ hla) _ hr))
    nr nla hq, ?_⟩⟩
  rintro ⟨b, hb, hin⟩
  have hb' := List.mem_append_right [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, WalkMem.memBytes),
    (c.ra, runBytes), (c.la, 24)] (hsb b hb)
  exact not_inRange_of_apart (Or.symm (hxo b hb' _ hr)) nr (hnw b (List.mem_append_left _ hb')) hq hin

/-- **The outputs' sources lie in blocks of `own`**: the `200 (nl j)` bytes from `ln j`, `j < L`. -/
def SrcIn (own : List Region) (L : Nat) (ln : Nat → BitVec 64) (nl : Nat → Nat) : Prop :=
  ∀ j < L, ∀ q, InRange (ln j) (200 * nl j) q → ∃ b ∈ own, InRange b.1 b.2 q

omit [Host] in
/-- **A steps' `Vec` whose block is among `own`'s**: its `200 N` bytes from its pointer do not wrap
and lie in a block of `own` (none for capacity `0`). -/
private theorem src_of {d : DataMem} {la : BitVec 64} {hv : VecHdr} {N : Nat}
    {own bo : List Region} (hvec : VecHdrAt d la hv N) (hlb : ∀ b ∈ hv.block 200, b ∈ bo)
    (hsub : bo ⊆ own) (hnw : ∀ r ∈ own, NoWrap r.1 r.2) :
    NoWrap hv.ptr (200 * N) ∧ ∀ q, InRange hv.ptr (200 * N) q → ∃ b ∈ own, InRange b.1 b.2 q := by
  have hle : N ≤ hv.cap.toNat := hvec.2.2.2
  by_cases hc0 : hv.cap = 0
  · have hz : hv.cap.toNat = 0 := by simp [hc0]
    have h0 : N = 0 := Nat.eq_zero_of_le_zero (by rw [hz] at hle; exact hle)
    subst h0
    refine ⟨?_, fun q hq ↦ ?_⟩
    · show hv.ptr.toNat + 200 * 0 ≤ 2 ^ 64
      rw [Nat.mul_zero, Nat.add_zero]
      exact Nat.le_of_lt hv.ptr.isLt
    · have hq' : (q - hv.ptr).toNat < 200 * 0 := hq
      rw [Nat.mul_zero] at hq'
      exact absurd hq' (Nat.not_lt_zero _)
  · have hm : (hv.ptr, 200 * hv.cap.toNat) ∈ hv.block 200 := Pool.FinishCall.mem_vecBlock 200 hc0
    have hown := hsub (hlb _ hm)
    have hnwb : NoWrap hv.ptr (200 * hv.cap.toNat) := hnw _ hown
    have hmul : 200 * N ≤ 200 * hv.cap.toNat := Nat.mul_le_mul_left 200 hle
    exact ⟨Nat.le_trans (Nat.add_le_add_left hmul _) hnwb,
      fun q hq ↦ ⟨_, hown, Nat.lt_of_lt_of_le hq hmul⟩⟩

/-- **The outputs' steps' `Vec`s at `AtFin`** (`OutsSite`, `SrcIn`): output `j` at `slot ob j`, `ob`
and the count the cut's `base` and `L`, is an `OutAt` (`AtFin.model`), whose steps' `Vec` header at
`560` (`OutAt.lanes`) gives its pointer at `568` and its length at `576`; its block is among the
output's blocks `obl j` (`WalkKit.heap_lanes` of its `KS.Heap`), which are `own`'s, so the sources
do not wrap and are off `steps`' header and block (`AtFin.ownSep`). -/
theorem AtFin.outsSite (h : AtFin c s t yp p n es' bl own σ tb st) {it base : BitVec 64}
    {L T : Nat} {h0 : VecHdr} {len0 : Nat} (hh : Pool.FinishCall.HeadPre c.R it base L T st.data.dmem)
    (hhdr : VecHdrAt st.data.dmem c.la h0 len0) :
    ∃ ln nl, OutsSite base L ln nl c.la h0 st.data.dmem ∧ SrcIn own L ln nl := by
  obtain ⟨_, gs, _, ob, obl, -, -, -, -, -, hout, -, hobl, h24, -, h16, -⟩ := h.model
  have eL : L = gs.length := hh.wL.2.symm.trans h16.2
  have eb : base = ob := BitVec.eq_of_toNat_eq (hh.wBase.2.symm.trans h24.2)
  have hnwo : ∀ r ∈ own, NoWrap r.1 r.2 := fun r hr ↦ (h.ownSep hhdr hr).1
  have key : ∀ j, ∃ v : BitVec 64 × Nat, j < L →
      WordAt st.data.dmem (Pool.FinishCall.outA base j + 568#64) 8 v.1.toNat ∧
      WordAt st.data.dmem (Pool.FinishCall.outA base j + 576#64) 8 v.2 ∧
      NoWrap v.1 (200 * v.2) ∧ ∀ q, InRange v.1 (200 * v.2) q → ∃ b ∈ own, InRange b.1 b.2 q := by
    intro j
    by_cases hj : j < L
    · rw [eL] at hj
      obtain ⟨⟨x, hx⟩, hheap, -⟩ := hout j gs[j] (List.getElem?_eq_getElem hj)
      have hlb := c.KS.heap_lanes _ _ _ _ _ _ _ _ _ _ hheap hx.lanes
      have hs := src_of hx.lanes hlb (hobl j hj) hnwo
      have e8 : SegRun.slot ob j + 560#64 + 8#64 = Pool.FinishCall.outA base j + 568#64 := by
        rw [BitVec.add_assoc (SegRun.slot ob j) 560#64 8#64, ← BitVec.ofNat_add 560 8, eb]
        rfl
      have e16 : SegRun.slot ob j + 560#64 + 16#64 = Pool.FinishCall.outA base j + 576#64 := by
        rw [BitVec.add_assoc (SegRun.slot ob j) 560#64 16#64, ← BitVec.ofNat_add 560 16, eb]
        rfl
      have hp := hx.lanes.2.1
      have hn := hx.lanes.2.2.1
      rw [e8] at hp
      rw [e16] at hn
      exact ⟨(x.lanes.ptr, _), fun _ ↦ ⟨hp, hn, hs.1, hs.2⟩⟩
    · exact ⟨(0, 0), fun h' ↦ absurd h' hj⟩
  choose v hv using key
  refine ⟨fun j ↦ (v j).1, fun j ↦ (v j).2, ⟨fun j hj ↦ (hv j hj).1, fun j hj ↦ (hv j hj).2.1,
    fun j hj ↦ (hv j hj).2.2.1, fun j hj q hq ↦ ?_⟩, fun j hj ↦ (hv j hj).2.2.2⟩
  obtain ⟨b, hb, hin⟩ := (hv j hj).2.2.2 q hq
  exact (h.ownSep hhdr hb).2 q hin

/-- The call's stack (`scratchRet` of `segments::run`'s) does not wrap (`Sofar.rtPre`). -/
theorem AtFin.stackNw (h : AtFin c s t yp p n es' bl own σ tb st) :
    NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) := by
  obtain ⟨⟨hS1, hS2, -⟩, -⟩ := h.base.sofar.rtPre
  have hS1' : c.S + segRunFrame ≤ (rspOf c.m0).toNat := hS1
  have hS2' : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := hS2
  unfold NoWrap
  rw [sub_ofNat_toNat hS1']
  exact stack_noWrap hS1' hS2'

/-- A byte none of the GOT slots is apart from them. -/
private theorem gotApart_one {q : BitVec 64} (h : OffGot q) : GotApart q 1 := by
  intro l hl i hi hin
  have hlt : (gotAddr l + BitVec.ofNat 64 i - q).toNat < 1 := hin
  have h0 : (gotAddr l + BitVec.ofNat 64 i - q).toNat = 0 := Nat.lt_one_iff.mp hlt
  have h1 : gotAddr l + BitVec.ofNat 64 i - q = 0#64 := BitVec.eq_of_toNat_eq (by simp [h0])
  have h2 := BitVec.sub_add_cancel (gotAddr l + BitVec.ofNat 64 i) q
  rw [h1, BitVec.zero_add] at h2
  exact h l hl i hi h2

/-- **`Quiet`'s part from the call's own state at `AtFin`** (`QuietBase`) for `steps`' header, its
block and the outputs' sources: each byte is one the call writes itself (an object, a block of
`bl ++ own`: `Sofar.wOk`, data memory, none of the runtime's or the GOT slots'); in no line
(the header: apart from every live block, `Sofar.objsLive`; a block: `LinesOffLv.not_inRange`); off
the stack (`Sofar.objsOff`, `Sofar.stackLive`). -/
theorem AtFin.quietBase (h : AtFin c s t yp p n es' bl own σ tb st) {L : Nat} {h0 : VecHdr}
    {len0 : Nat} {lines : Nat → BitVec 64 × Nat} {ln : Nat → BitVec 64} {nl : Nat → Nat}
    (hhdr : VecHdrAt st.data.dmem c.la h0 len0)
    (hlive : ∀ i < c.threads, 0 < (lines i).2 → lineBlock (lines i) ∈ σ.live)
    (hlo : LinesOffLv c.threads lines (bl ++ own)) (hsrc : SrcIn own L ln nl) :
    ∀ q, InRange c.la 24 q ∨ InRegions (h0.block 200) q ∨ (∃ j < L, InRange (ln j) (200 * nl j) q) →
      QuietBase c.R (finS c) c.threads σ lines st.data.dmem q := by
  obtain ⟨_, _, _, _, _, -, -, -, -, hobj, -⟩ := h.model
  obtain ⟨_, _, _, _, _, _, hk, -, -, -, -, -, hv, -, hbl, -⟩ := hobj
  have e0 : h0 = hk := vecHdr_eq hhdr hv
  have so := h.base.sofar
  have hlv : ∀ b ∈ bl ++ own, b ∈ σ.live := fun b hb ↦ so.live_of_lv hb
  have hnwS := h.stackNw
  have hw : ∀ q, Wable c (bl ++ own) q →
      (st.data.dmem.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 :=
    fun q hq ↦ ⟨(so.wOk q hq).2.2.2.2, (so.wOk q hq).1, gotApart_one (so.wOk q hq).2.2.2.1⟩
  have hblk : ∀ b ∈ bl ++ own, ∀ q, InRange b.1 b.2 q →
      QuietBase c.R (finS c) c.threads σ lines st.data.dmem q := by
    intro b hb q hq
    obtain ⟨hm, hno, hg⟩ := hw q (Or.inr ⟨b, List.mem_append_right _ hb, hq⟩)
    have hbL := hlv b hb
    exact ⟨hm, hno, hg, fun i hi ↦ hlo.not_inRange so.apart hlv hlive hb hi hq,
      fun hs ↦ not_inRange_of_apart (so.stackLive b hbL) (so.apart.2.2 b hbL).2.1 hnwS hq
        ((stk_iff c st.data.dmem q).1 hs)⟩
  intro q hq
  rcases hq with hq | ⟨b, hb, hin⟩ | ⟨j, hj, hin⟩
  · have hobj : (c.la, 24) ∈ objRegions c :=
      show (c.la, 24) ∈ [(c.res, walkResBytes), (c.ma, WalkMem.memBytes), (c.ra, runBytes), (c.la, 24)] from
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hla : (c.la, 24) ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, WalkMem.memBytes),
        (c.ra, runBytes), (c.la, 24)] :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    have nla : NoWrap c.la 24 := h.objs.1.1 _ (List.mem_append_left _ (List.mem_append_left _ hla))
    obtain ⟨hm, hno, hg⟩ := hw q (Or.inr ⟨(c.la, 24), List.mem_append_left _ hobj, hq⟩)
    refine ⟨hm, hno, hg, fun i hi hl ↦ ?_, fun hs ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos (lines i).2 with hz | hpos
      · unfold InRange at hl
        simp [lineBlock, hz] at hl
      · have hL := hlive i hi hpos
        exact not_inRange_of_apart (so.objsLive _ hobj _ hL) nla (so.apart.2.2 _ hL).2.1 hq hl
    · exact not_inRange_of_apart (so.objsOff _ hobj) nla hnwS hq ((stk_iff c st.data.dmem q).1 hs)
  · have hb' : b ∈ bl ++ own := List.mem_append_left _ (by
      rw [hbl]
      rw [e0] at hb
      exact List.mem_append_right _ hb)
    exact hblk b hb' q hin
  · obtain ⟨b, hb, hin'⟩ := hsrc j hj q hin
    exact hblk b (List.mem_append_right _ hb) q hin'

omit [Host] in
/-- `n` bytes from `x`, `k` of them past `x` below `2 ^ 64`: `x + k`'s number is `x`'s plus `k`. -/
private theorem toNat_add_of {x : BitVec 64} {k : Nat} (h : x.toNat + k < 2 ^ 64) :
    (x + BitVec.ofNat 64 k).toNat = x.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left k _) h), Nat.mod_eq_of_lt h]

omit [Host] in
private theorem out_offs {j L H : Nat} (hj : j < L) (hH : H ≤ 160) :
    584 * j < 584 * L ∧ 584 * j + 48 < 584 * L ∧ 584 * j + (48 + (H + 8)) < 584 * L := by
  omega

omit [Host] in
private theorem out_inBlock {x j L H : Nat} (hj : j < L) (hH : H ≤ 160) :
    x ≤ x + 584 * j + 48 + (H + 8) ∧ x + 584 * j + 48 + (H + 8) + 16 ≤ x + 584 * L := by
  omega

omit [Host] in
private theorem tbl_H_le (tb : ProverX64V3Clmul.Trace.Append.Tbl) : tb.H ≤ 160 := by
  cases tb <;> decide

omit [Host] in
/-- A block of a byte or more holds its first byte. -/
private theorem inRange_first' {b : Region} (h : 0 < b.2) : InRange b.1 b.2 b.1 := by
  show (b.1 - b.1).toNat < b.2
  rw [BitVec.sub_self]
  simpa using h

/-- **The outputs' blocks at `AtFin`** (`AppBs`, `Bs` the blocks `own`): live and of a byte or more
(`AtFin.ownLive`), none of `steps`' block (`AtFin.ownSep`), in no line (`LinesOffLv.not_inRange`),
none of the `RowSet`'s (those are `bl`'s, `AtFin.sfBlk_sep`, and `bl` and `own` are apart,
`AtFin.objs`); output `j`'s table `tb` `Rows`' pointer and length in the outputs' block `(base, 584 L)`
(`AtFin.model`), not wrapping. -/
theorem AtFin.appBs (h : AtFin c s t yp p n es' bl own σ tb st) {h0 : VecHdr} {len0 : Nat}
    (hhdr : VecHdrAt st.data.dmem c.la h0 len0) {lines : Nat → BitVec 64 × Nat}
    (hlive : ∀ i < c.threads, 0 < (lines i).2 → lineBlock (lines i) ∈ σ.live)
    (hlo : LinesOffLv c.threads lines (bl ++ own)) {it base : BitVec 64} {L T : Nat}
    (hh : Pool.FinishCall.HeadPre c.R it base L T st.data.dmem) {A : Pool.FinishCall.ASrc}
    (hB : A.Bs = own) (hw : Pool.FinishCall.RsWords A st.data.dmem (c.ra + 48#64)) :
    AppBs A σ h0 c.threads lines base L := by
  have so := h.base.sofar
  obtain ⟨_, gs, _, ob, _, -, -, -, -, -, -, hown, -, h24, -, h16, -⟩ := h.model
  have eL : L = gs.length := hh.wL.2.symm.trans h16.2
  have eb : base = ob := BitVec.eq_of_toNat_eq (hh.wBase.2.symm.trans h24.2)
  have hob : (base, 584 * L) ∈ own := by
    rw [eb, eL]
    exact hown
  have nob : NoWrap base (584 * L) := (h.ownSep hhdr hob).1
  obtain ⟨-, hpw⟩ := h.objs.1
  obtain ⟨-, -, hxo⟩ := List.pairwise_append.1 hpw
  -- output `j`'s table `tb` `Rows`' pointer: `base + 584 j + 48 + H + 8`
  have hA : ∀ (tb' : ProverX64V3Clmul.Trace.Append.Tbl) j, j < L →
      (Pool.FinishCall.outA base j + 48#64 + BitVec.ofNat 64 (tb'.H + 8)).toNat =
        base.toNat + 584 * j + 48 + (tb'.H + 8) := fun tb' j hj ↦ by
    obtain ⟨o1, o2, o3⟩ := out_offs hj (tbl_H_le tb')
    have e1 := toNat_add_of (x := base) (k := 584 * j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left o1 _) nob)
    have b2 : (base + BitVec.ofNat 64 (584 * j)).toNat + 48 < 2 ^ 64 := by
      rw [e1, Nat.add_assoc]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left o2 _) nob
    have e2 := toNat_add_of b2
    have b3 : (base + BitVec.ofNat 64 (584 * j) + BitVec.ofNat 64 48).toNat + (tb'.H + 8) < 2 ^ 64 := by
      rw [e2, e1, Nat.add_assoc, Nat.add_assoc]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left o3 _) nob
    have e3 := toNat_add_of b3
    show (base + BitVec.ofNat 64 (584 * j) + BitVec.ofNat 64 48 + BitVec.ofNat 64 (tb'.H + 8)).toNat = _
    rw [e3, e2, e1]
  refine ⟨?_, ?_, ?_, ?_, fun tb' j hj ↦ ?_, fun tb' j hj ↦ ?_⟩
  · rw [hB]
    exact h.ownLive
  · rw [hB]
    intro b hb hs
    have hq := inRange_first' (h.ownLive b hb).2
    exact ((h.ownSep hhdr hb).2 b.1 hq).2 ⟨b, hs, hq⟩
  · rw [hB]
    exact fun b hb i hi q hq ↦
      hlo.not_inRange so.apart (fun x hx ↦ so.live_of_lv hx) hlive (List.mem_append_right _ hb) hi hq
  · rw [hB]
    intro b hb hsf
    obtain ⟨tb', -, hb'⟩ := List.mem_flatMap.1 hsf
    have hbl := (h.sfBlk_sep hw hhdr tb' b hb').1
    exact start_ne_of_apart (hxo b (List.mem_append_right _ hbl) b hb)
      (h.ownLive b hb).2 (h.ownLive b hb).2 rfl
  · obtain ⟨i1, i2⟩ := out_inBlock (x := base.toNat) hj (tbl_H_le tb')
    refine ⟨(base, 584 * L), by rw [hB]; exact hob, ?_, ?_⟩
    · show base.toNat ≤ _
      rw [hA tb' j hj]
      exact i1
    · show _ ≤ base.toNat + 584 * L
      rw [hA tb' j hj]
      exact i2
  · obtain ⟨-, i2⟩ := out_inBlock (x := base.toNat) hj (tbl_H_le tb')
    show _ + 16 ≤ 2 ^ 64
    rw [hA tb' j hj]
    exact Nat.le_trans i2 nob

/-- **The runtime's state at `AtFin`**, from `Sofar.rtPre`. -/
theorem AtFin.rtAt (h : AtFin c s t yp p n es' bl own σ tb st) : RtAt c.rt σ st.data.dmem := by
  have hp := h.base.sofar.rtPre
  exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.2.1⟩

/-- **The frame at `AtFin`** (`FrameSite` on `finS`): from the call's stack (`Sofar.rtPre`: data
memory not wrapping, not the runtime's, off its GOT slots; `Sofar.stackLive`: off every live block),
the entry's RSP `8` past a multiple of `16`, and the fixups' job's chain (the frame's
`[704, 1048)`) below `2 ^ 63`. -/
theorem AtFin.frameSite (h : AtFin c s t yp p n es' bl own σ tb st)
    (halign : (rspOf c.m0).toNat % 16 = 8) (hchain : c.R.toNat + 1048 ≤ 2 ^ 63) :
    FrameSite (finS c) c.R σ st.data.dmem := by
  obtain ⟨⟨hS1, hS2, hmap⟩, -, hla, hown, -, hgot⟩ := h.base.sofar.rtPre
  have hS1' : c.S + segRunFrame ≤ (rspOf c.m0).toNat := hS1
  have hS2' : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := hS2
  have h1 : finS c = c.S + WalkMem.walkFrame := rfl
  have h2 : segRunFrame = 2448 + WalkMem.walkFrame := rfl
  have hR : c.R.toNat = (rspOf c.m0).toNat - 2440 := sub_ofNat_toNat (by omega)
  refine ⟨⟨by rw [hR]; omega, by rw [hR]; omega⟩, by rw [hR]; omega, hchain,
    fun q hq ↦ ?_, fun l hl i hi hin ↦ hgot l hl i hi ((stk_iff c st.data.dmem _).1 hin),
    fun q hq ↦ ?_⟩
  · have hq' := (stk_iff c st.data.dmem q).1 hq
    refine ⟨?_, hown q hq'⟩
    have e : q = (rspOf (c.virt st.data.dmem) - BitVec.ofNat 64 (c.S + segRunFrame)) +
        BitVec.ofNat 64 (q - (rspOf (c.virt st.data.dmem) - BitVec.ofNat 64 (c.S + segRunFrame))).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [e]
    exact hmap _ hq'
  · rintro ⟨b, hb, hin⟩
    have hq' := (stk_iff c st.data.dmem q).1 hq
    have e : q = b.1 + BitVec.ofNat 64 (q - b.1).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have hnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) := by
      unfold NoWrap
      rw [sub_ofNat_toNat hS1']
      exact stack_noWrap hS1' hS2'
    refine NativeRustcX64.Apart.not_inRange (h.base.sofar.stackLive b hb) (hla.2.2 b hb).2.1 hnw hin ?_
    rw [← e]
    exact hq'

/-! ## `finish`'s read-only objects -/

/-- `finish`'s read-only regions (`FinishRoAt`'s and `AppendRoAt`'s): the `call` words of the
fixups' and the count pass's jobs' vtables, the fixups' jump table; `RowSet::append`'s vtables'
`call` words and `IN_TASK`'s TLS descriptor (`appendRoRegions`). -/
def finishRoRegions : List Region :=
  [((Kraken.label! fixVt).toBitVec + BitVec.ofNat 64 vtableCall, 8),
    ((Kraken.label! cntVt).toBitVec + BitVec.ofNat 64 vtableCall, 8), (addrOf fixupsJT, 24)] ++
    appendRoRegions

theorem finishRoRegions_sub : ∀ r ∈ finishRoRegions, r ∈ segRunRoRegions := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  swap
  · exact segRunRoRegions_of_append hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))

/-- **`finish`'s read-only objects** in memory `d`, the runtime at `σ`: `FinishRoAt` (the vtables'
`call` words, the jump table) and `AppendRoAt` (`RowSet::append`'s vtables' `call` words, `IN_TASK`'s
TLS descriptor), each region data memory, not wrapping, off the call's stack, none of it the
runtime's, apart from the GOT slots. -/
structure FinEnv (c : Ctx) (σ : RtState) (d : DataMem) : Prop where
  ro : FinishRoAt d
  app : AppendRoAt d
  area : ∀ r ∈ finishRoRegions, Area c σ d r.1 r.2 ∧ GotApart r.1 r.2

/-- **`FinEnv` from `segments::run`'s precondition** on the memory `d` (`SegRunPre.segRo`). -/
theorem FinEnv.of_pre {c : Ctx} {σ : RtState} {x es bl tb} {d : DataMem}
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d)) :
    FinEnv c σ d where
  ro := h.segRo.1.2.2.2.2.1
  app := h.segRo.1.2.2.2.2.2
  area r hr := by
    obtain ⟨hm, hn, hg, hx⟩ := h.segRo.2.1 r (finishRoRegions_sub r hr)
    exact ⟨⟨hm, hn, fun i hi ↦ (hx i hi).1, fun i hi ↦ (hx i hi).2.1⟩, hg⟩

/-- A byte of `n` bytes off the GOT slots is off them. -/
private theorem gotApart_byte {b q : BitVec 64} {n : Nat} (hg : GotApart b n) (h : InRange b n q) :
    GotApart q 1 := by
  intro l hl j hj hq
  have e : gotAddr l + BitVec.ofNat 64 j = q := by
    have h0 : (gotAddr l + BitVec.ofNat 64 j - q).toNat = 0 := by unfold InRange at hq; omega
    have h1 : gotAddr l + BitVec.ofNat 64 j - q = 0#64 := BitVec.eq_of_toNat_eq (by simp [h0])
    have h2 := BitVec.sub_add_cancel (gotAddr l + BitVec.ofNat 64 j) q
    rw [h1, BitVec.zero_add] at h2
    exact h2.symm
  exact hg l hl j hj (by rw [e]; exact h)

/-- **`finish`'s read-only objects at the site** (`FinishRoSite` on `finS`) from `FinEnv`. -/
theorem FinEnv.roSite {c : Ctx} {σ : RtState} {d : DataMem} (E : FinEnv c σ d) :
    FinishRoSite (finS c) c.R σ d := by
  obtain ⟨⟨f40, fnw, c40, cnw, jt, jtl⟩, -, area⟩ := E
  obtain ⟨⟨-, -, fscr, -⟩, -⟩ := area _ (List.mem_append_left _ List.mem_cons_self)
  obtain ⟨⟨-, -, cscr, cown⟩, cgot⟩ :=
    area _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact ⟨f40, fnw, fun i hi hs ↦ fscr i hi ((stk_iff c d _).1 hs), c40, cnw,
    fun i hi hs ↦ cscr i hi ((stk_iff c d _).1 hs), cown,
    fun i hi ↦ gotApart_byte cgot (ProverX64V3Clmul.Hints.inRange_off0 hi), jt, jtl⟩

omit [Host] in
/-- Table `tb`'s vtable and row layout are among `appendVts` (`Tbl.vtLabel`, `Tbl.kind`). -/
theorem vt_mem (tb : Tbl) : (tb.vtLabel, tb.kind) ∈ appendVts := by
  cases tb
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- **`RowSet::append`'s read-only objects at the site** (`AppRo`) from `FinEnv`'s `AppendRoAt`:
table `tb`'s vtable is `appendVts`' entry `(tb.vtLabel, tb.kind)` (`vt_mem`). -/
theorem FinEnv.appRo {c : Ctx} {σ : RtState} {d : DataMem} (E : FinEnv c σ d) : AppRo d where
  vt tb := (E.app.1 _ (vt_mem tb)).1
  vtNw tb := (E.app.1 _ (vt_mem tb)).2
  xtlsNw := E.app.2.1
  xtlsOff := E.app.2.2

/-- **`FinEnv` at `AtFin`**, carried from the entry's precondition: `finish`'s regions are none of
what the call may change (`Sofar.same`: the runtime's, the stack, the writes `W`, the bytes
`segments::run`'s blocks `bl0` hold, unmapped bytes; `SegRunPre.segRo`) but `TABLE`'s memory, which
`htb` excludes for the table at `AtFin` (`OffTable`, as `RunEnv.roTable` for `roData`; `TABLE` and
its blocks not wrapping, `Sofar.table`); the runtime owns none of them (`Sofar.own`). -/
theorem AtFin.finEnv (h : AtFin c s t yp p n es' bl own σ tb st)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (htb : OffTable tb finishRoRegions) :
    FinEnv c σ st.data.dmem := by
  have so := h.base.sofar
  have key : ∀ r ∈ finishRoRegions, ∀ q, InRange r.1 r.2 q →
      st.data.dmem.get? q = c.m0.dmem.get? q ∧ ¬ σ.own q := by
    intro r hr q hq
    obtain ⟨hm, hn, -, hx⟩ := h0.segRo.2.1 r (finishRoRegions_sub r hr)
    have e : q = r.1 + BitVec.ofNat 64 (q - r.1).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have hi : (q - r.1).toNat < r.2 := hq
    have htm : ¬ TableMem tb q := by
      have hd := (so.table c.tb0 h0.table.1).1
      rintro (h1 | ⟨hh, rfl, b, hb, hin⟩)
      · exact NativeRustcX64.Apart.not_inRange (htb r hr).1 hn hd.2.1 hi (by rw [← e]; exact h1)
      · exact NativeRustcX64.Apart.not_inRange ((htb r hr).2 hh rfl b hb) hn
          (hd.2.2.2.2.2.2.2.1 b hb).2.2 hi (by rw [← e]; exact hin)
    obtain ⟨hscr, hown0, hww, -, hew, -⟩ := hx _ hi
    have hmq := hm _ hi
    rw [← e] at hscr hown0 hww hew hmq
    have hnone : ¬ (c.m0.dmem.get? q).isNone := fun h1 ↦ by
      rw [Option.isNone_iff_eq_none] at h1
      rw [h1] at hmq
      exact absurd hmq (by simp)
    refine ⟨so.same q ?_, fun ho ↦ ?_⟩
    · rintro (h1 | h1 | (h1 | h1) | h1 | h1)
      · exact hown0 h1
      · refine hscr ?_
        unfold scratch InRange at h1
        unfold scratchRet InRange
        omega
      · exact hww h1
      · exact hew h1
      · exact htm h1
      · exact hnone h1
    · rcases so.own q ho with h1 | h1 | ⟨r', hr', hq'⟩
      · exact hown0 h1
      · exact hnone h1
      · exact hww ⟨r', List.mem_append_right _ hr', hq'⟩
  obtain ⟨f40, fnw, c40, cnw, jt, jtl⟩ := h0.segRo.1.2.2.2.2.1
  obtain ⟨av, tnw, toff⟩ := h0.segRo.1.2.2.2.2.2
  have hf : ((Kraken.label! fixVt).toBitVec + BitVec.ofNat 64 vtableCall, 8) ∈ finishRoRegions :=
    List.mem_append_left _ List.mem_cons_self
  have hc : ((Kraken.label! cntVt).toBitVec + BitVec.ofNat 64 vtableCall, 8) ∈ finishRoRegions :=
    List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hj : (addrOf fixupsJT, 24) ∈ finishRoRegions :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hav : ∀ v ∈ appendVts,
      ((Kraken.label! v.1).toBitVec + BitVec.ofNat 64 vtableCall, 8) ∈ finishRoRegions :=
    fun v hv ↦ List.mem_append_right _ (mem_appendRoRegions_vt hv)
  have htl : (addrOf inTaskTlsld, 16) ∈ finishRoRegions :=
    List.mem_append_right _ mem_appendRoRegions_tls
  refine ⟨⟨f40.of_agree fun i hi ↦ (key _ hf _ (ProverX64V3Clmul.Hints.inRange_off0 hi)).1, fnw,
    c40.of_agree fun i hi ↦ (key _ hc _ (ProverX64V3Clmul.Hints.inRange_off0 hi)).1, cnw,
    fun i hi ↦ ?_, jtl⟩,
    ⟨fun v hv ↦ ⟨(av v hv).1.of_agree fun i hi ↦
        (key _ (hav v hv) _ (ProverX64V3Clmul.Hints.inRange_off0 hi)).1, (av v hv).2⟩, tnw,
      toff.of_agree fun i hi ↦ (key _ htl _ (ProverX64V3Clmul.Hints.inRange_off (by omega))).1⟩,
    fun r hr ↦ ?_⟩
  · obtain ⟨v, hv, he⟩ := jt i hi
    exact ⟨v, hv.of_agree fun j hj' ↦
      (key _ hj _ (ProverX64V3Clmul.Hints.inRange_off (by omega))).1, he⟩
  · obtain ⟨hm, hn, hg, hx⟩ := h0.segRo.2.1 r (finishRoRegions_sub r hr)
    exact ⟨⟨fun i hi ↦ so.kept _ (hm i hi), hn, fun i hi ↦ (hx i hi).1,
      fun i hi ↦ (key r hr _ (ProverX64V3Clmul.Hints.inRange_off0 hi)).2⟩, hg⟩

/-- **`finish`'s read-only regions in no live block at `AtFin`**, carried from the entry
(`SegRunPre.segRo`: each region's bytes in no live block of `σ0`): a block live at `AtFin`
(`Sofar.swap`) was live at the entry, or is the call's own (`Sofar.handed`: one of the caller's
blocks `bl0`, live at the entry (`SegRunPre.live`), or handed out of bytes the runtime owned,
unmapped or the caller's blocks', which no region's byte is: `SegRunPre.segRo`), or one of the
`TABLE` built since, apart from the regions (`htb`). -/
theorem AtFin.roOffLive (h : AtFin c s t yp p n es' bl own σ tb st)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (htb : OffTable tb finishRoRegions) :
    ∀ r ∈ finishRoRegions, ∀ q, InRange r.1 r.2 q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := by
  have so := h.base.sofar
  intro r hrm q hqr b hb hin
  obtain ⟨hm, hn, -, hx⟩ := h0.segRo.2.1 r (finishRoRegions_sub r hrm)
  have e : r.1 + BitVec.ofNat 64 (q - r.1).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hi : (q - r.1).toNat < r.2 := hqr
  have hown0 : ¬ c.σ0.own q := by
    have h1 := (hx _ hi).2.1
    rwa [e] at h1
  have hmq : (c.m0.dmem.get? q).isSome := by
    have h1 := hm _ hi
    rwa [e] at h1
  have hlv0 : ∀ b' ∈ c.σ0.live, ¬ InRange b'.1 b'.2 q := by
    have h1 := (hx _ hi).2.2.2.2.2.2
    rwa [e] at h1
  rcases (so.swap b).1 hb with ⟨hb0, -⟩ | hb'
  · exact hlv0 b hb0 hin
  rcases List.mem_append.1 hb' with hlv | htn
  · rcases so.handed b hlv with hbl | hd
    · exact hlv0 b (h0.live b hbl).1 hin
    · have hj : (q - b.1).toNat < b.2 := hin
      have hy := (hd.2.2 _ hj).1
      have eb : b.1 + BitVec.ofNat 64 (q - b.1).toNat = q := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [eb] at hy
      rcases hy with hy | hy | ⟨b', hb', hin'⟩
      · exact hown0 hy
      · rw [Option.isNone_iff_eq_none.mp hy] at hmq
        cases hmq
      · exact hlv0 b' (h0.live b' hb').1 hin'
  · obtain ⟨hg, rfl, hbt⟩ := mem_tableNew htn
    have hnwb : NoWrap b.1 b.2 := (so.apart.2.2 b hb).2.1
    exact NativeRustcX64.Apart.not_inRange ((htb r hrm).2 hg rfl b hbt) hn hnwb hi
      (by rw [e]; exact hin)

/-- **`finish`'s vtable slots in no live block at `AtFin`** (`SlotsOffLive`): `AtFin.roOffLive` for
the two slots' regions. -/
theorem AtFin.slotsOffLive (h : AtFin c s t yp p n es' bl own σ tb st)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (htb : OffTable tb finishRoRegions) : SlotsOffLive σ := by
  intro q hq
  rcases hq with hq | hq
  · exact h.roOffLive h0 htb _ (List.mem_append_left _ List.mem_cons_self) q hq
  · exact h.roOffLive h0 htb _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) q hq

/-- **`finish`'s read-only regions are none of the `Run`'s bytes** (`ra`, `runBytes`): at the entry
no byte of theirs is one `walk::<Mem>` writes (`SegRunPre.segRo`), the `Run` (RCX) among those. -/
theorem ro_notRun
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0) :
    ∀ r ∈ finishRoRegions, ∀ q, InRange r.1 r.2 q → ¬ InRange c.ra SegRun.runBytes q := by
  intro r hr q hq hrun
  obtain ⟨-, -, -, hx⟩ := h0.segRo.2.1 r (finishRoRegions_sub r hr)
  have e : r.1 + BitVec.ofNat 64 (q - r.1).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hw := (hx _ (show (q - r.1).toNat < r.2 from hq)).2.2.1
  rw [e] at hw
  exact hw ⟨(reg c.m0 .rcx, SegRun.runBytes), List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), hrun⟩

/-- **A word of the `RowSet`'s header is a byte of the `Run`**: the `RowSet`'s 192 bytes at
`ra + 48` lie inside the run's 288 at `ra` (`AtFin.objs`). -/
theorem AtFin.hdr_run (h : AtFin c s t yp p n es' bl own σ tb st) (tb' : Tbl) {q : BitVec 64}
    (hq : InRange (c.ra + 48#64 + BitVec.ofNat 64 tb'.H) 32 q) : InRange c.ra SegRun.runBytes q := by
  have hq' := Pool.FinishCall.hdr_rows h.rowsNw tb' hq
  have hra : NoWrap c.ra SegRun.runBytes := h.objs.1.1 _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have h288 : c.ra.toNat + 288 ≤ 2 ^ 64 := hra
  have e : (c.ra + 48#64).toNat = c.ra.toNat + 48 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hq'
  rw [ProverX64V3Clmul.Runtime.inRange_iff hra]
  show c.ra.toNat ≤ q.toNat ∧ q.toNat < c.ra.toNat + 288
  omega

/-- **The fixed bytes `RowSet::append` keeps, at `AtFin`** (`AppFixed`, the `RowSet` at `ra + 48`):
- in no live block: the `RowSet`'s words, a byte of the `Run`, apart from every live block
  (`Sofar.objsLive`); the vtables' slots and the TLS descriptor, regions of `finishRoRegions`
  (`AtFin.roOffLive`); the statics, `IN_TASK`, `WORKER_ID` and the workers' cells by the pool's
  invariant (`OffLive`, `hol`);
- the cells off the GOT slots: `TlsScratch` (`PoolSite.tls`);
- the `RowSet`'s words none of the vtables' slots or the TLS descriptor (`ro_notRun`), nor of the
  statics or `WORKER_ID` (`hra`: the `Run` apart from them). -/
theorem AtFin.appFixed (h : AtFin c s t yp p n es' bl own σ tb st)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (htb : OffTable tb finishRoRegions) {it cell : BitVec 64} {w0 : Nat} {tbs : Nat → BitVec 64}
    {off : Nat} {lines : Nat → BitVec 64 × Nat}
    (PS : PoolSite c.threads it cell w0 σ tbs off lines st.data.dmem)
    (hol : ProverX64V3Clmul.Runtime.OffLive σ c.threads it cell tbs off)
    (hra : ∀ q, InRange c.ra SegRun.runBytes q → ¬ ProverX64V3Clmul.Runtime.Statics q ∧ ¬ InRange cell 8 q) :
    Pool.FinishCall.AppFixed σ it cell c.threads tbs off (c.ra + 48#64) := by
  have hvt : ∀ t : Tbl,
      ((Kraken.label! (t.vtLabel, t.kind).1).toBitVec + BitVec.ofNat 64 vtableCall, 8) ∈ finishRoRegions :=
    fun t ↦ List.mem_append_right _ (mem_appendRoRegions_vt (vt_mem t))
  have htl : (addrOf inTaskTlsld, 16) ∈ finishRoRegions :=
    List.mem_append_right _ mem_appendRoRegions_tls
  have hnwR : NoWrap c.ra SegRun.runBytes := h.objs.1.1 _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have hrO : (c.ra, SegRun.runBytes) ∈ objRegions c :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨fun q hq hl ↦ ?_, fun i hi q hq ↦ ((PS.tls i hi).2.2.2 q hq).2.1, fun tb' q hq ↦ ?_⟩
  · obtain ⟨b, hb, hin⟩ := hl
    rcases hq with ⟨t, hh | hv⟩ | hs | hi | hc | hx | hsc
    · exact not_inRange_of_apart (h.base.sofar.objsLive _ hrO b hb) hnwR
        (h.base.sofar.apart.2.2 b hb).2.1 (h.hdr_run t hh) hin
    · exact h.roOffLive h0 htb _ (hvt t) q hv b hb hin
    · exact hol q (.inl hs) b hb hin
    · exact hol q (.inr (.inl hi)) b hb hin
    · exact hol q (.inr (.inr (.inl hc))) b hb hin
    · exact h.roOffLive h0 htb _ htl q hx b hb hin
    · exact hol q (.inr (.inr (.inr hsc))) b hb hin
  · have hr := h.hdr_run tb' hq
    exact ⟨fun ⟨t, ht⟩ ↦ ro_notRun h0 _ (hvt t) q ht hr, (hra q hr).1, (hra q hr).2,
      fun ht ↦ ro_notRun h0 _ htl q ht hr⟩

/-- **The pool's memory in its own live blocks, none of the run's, at `AtFin`** (`PoolBlks` for
`bl ++ own`, `Sofar`'s `lv`): `live` from the site's `PoolSite` (`PoolBlks.of_site`); `off` from
`Sofar.fresh`, no block of `lv` holding a byte the pool's environment reads (`E.reads`), given the
pool's memory among those bytes (`hEr`).

`hEr` is an explicit premise. Producer: the instance of `DispatchEnv` (`cpu::prove`'s environment),
whose `reads` are `PoolReady`'s bytes (`PoolReads`, the pool's memory among them: `DispatchReads`'
first disjunct), as `hWpW` (Launch/Pool.lean) states the pool's memory among its `writes`. -/
theorem AtFin.poolBlks (h : AtFin c s t yp p n es' bl own σ tb st) {it cell : BitVec 64}
    {w0 off : Nat} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat}
    (PS : PoolSite c.threads it cell w0 σ tbs off lines st.data.dmem)
    (hEr : 2 ≤ c.threads → ∀ pp wq, PoolAt pp wq c.threads st.data.dmem →
      ∀ q, PoolMem pp wq c.threads st.data.dmem q → c.E.reads (c.virt st.data.dmem) q) :
    Pool.FinishCall.PoolBlks c.threads σ (bl ++ own) st.data.dmem :=
  Pool.FinishCall.PoolBlks.of_site PS fun hT pp wq hpa b hb q hin hq ↦
    (h.base.sofar.fresh b hb).2.2.2 q (hEr hT pp wq hpa q hq) hin

/-- **`FinishPre` at `AtFin`**: from the cut's facts (`SegRun.AtCut`, as `AtFin.cut` gives them),
the entry's precondition (`SegRunPre`: RSP `8` past a multiple of `16`; `finish`'s read-only objects,
`AtFin.finEnv`; the vtables' slots in no live block, `AtFin.slotsOffLive`; `RowSet::append`'s fixed
bytes, `AtFin.appFixed`, with the pool's `OffLive` (`hol`) and the `Run` apart from the statics and
`WORKER_ID` (`hra`); the pool's memory in its own live blocks, none of the run's blocks `bl ++ own`
(`AtFin.poolBlks`, `AtFin.appPool`, given the pool's memory among the bytes the pool's environment
reads, `hEr`)),
the thread's pool environment (`PoolSite`, `TlsLayout`), `steps`' header and block
(`AtFin.steps`) and the rest by dispatch (`FixRest`, `CntRest`, `FinRest`); the frame's words and
the runtime's state from `AtFin`. `finish`'s stack is `finS c`, the run's state `ra`, `steps` `la`,
the `RowSet` `ra + 48`, the counts the run's (`AtFin.runCounts`: `P` at `hc.ptr`). -/
theorem AtFin.finishPre (h : AtFin c s t yp p n es' bl own σ tb st) {it base : BitVec 64} {L : Nat}
    {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop}
    (hcut : SegRun.AtCut c.plan yp p (Pass.bs n c.threads) c.R it base c.ma c.ra L c.threads fx sb
      st.data.dmem)
    (hpre : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (htb : OffTable tb finishRoRegions) (hchain : c.R.toNat + 1048 ≤ 2 ^ 63)
    {Sw Sd Sa Sr Sm Sap Sf : Nat} {cell tbk : BitVec 64} {seg : Nat → BitVec 64} {w0 : Nat}
    {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat} {h0 hc : VecHdr} {len0 P : Nat}
    {B0 : List UInt8} {ln : Nat → BitVec 64} {nl : Nat → Nat}
    (PS : PoolSite c.threads it cell w0 σ tbs off lines st.data.dmem)
    (hL : TlsLayout c.threads it cell tbs off)
    (hol : ProverX64V3Clmul.Runtime.OffLive σ c.threads it cell tbs off)
    (hra : ∀ q, InRange c.ra SegRun.runBytes q → ¬ ProverX64V3Clmul.Runtime.Statics q ∧ ¬ InRange cell 8 q)
    (hEr : 2 ≤ c.threads → ∀ pp wq, PoolAt pp wq c.threads st.data.dmem →
      ∀ q, PoolMem pp wq c.threads st.data.dmem q → c.E.reads (c.virt st.data.dmem) q)
    (hhdr : VecHdrAt st.data.dmem c.la h0 len0) (hcnt : VecHdrAt st.data.dmem (c.ra + 24#64) hc P)
    (F : FixRest (finS c) Sw Sd c.R it cell base L c.threads σ tbs off lines fx sb st.data.dmem)
    (C : CntRest (finS c) Sa c.R it base c.ra hc.ptr seg L P c.threads σ tbs off lines cell
      st.data.dmem)
    (St : StepsSite σ st.data.dmem h0 len0 B0) (O : OutsSite base L ln nl c.la h0 st.data.dmem)
    (hsrc : SrcIn own L ln nl) (hlo : LinesOffLv c.threads lines (bl ++ own))
    (N : FinRest (finS c) Sw Sd Sr Sm Sap Sf c.R it cell base c.ra hc.ptr seg L P c.threads σ tbs off
      lines fx c.la h0 len0 ln nl tbk (c.ra + 48#64) own st.data.dmem) :
    FinishPre c.rt (finS c) Sw Sd Sa Sr Sm Sap Sf c.R it cell base c.ra hc.ptr seg L P c.threads w0 σ
      tbs off lines fx sb c.la h0 len0 B0 ln nl tbk (c.ra + 48#64) st.data.dmem := by
  obtain ⟨_, hs⟩ := h.slots
  have wMask : WordAt st.data.dmem (c.R + 984#64) 8 (2 ^ 55 - 2) := by
    rw [show (2 ^ 55 - 2 : Nat) = 36028797018963966 by norm_num]
    exact hs.mask
  have e32 : c.ra + 24#64 + 8#64 = c.ra + 32#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e40 : c.ra + 24#64 + 16#64 = c.ra + 40#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have rsTot : WordAt st.data.dmem (c.ra + 32#64) 8 hc.ptr.toNat := by rw [← e32]; exact hcnt.2.1
  have rsP : WordAt st.data.dmem (c.ra + 40#64) 8 P := by rw [← e40]; exact hcnt.2.2.1
  exact finishPre_of hcut.head hcut.outs PS h.rtAt (h.frameSite hpre.align hchain)
    (h.finEnv hpre htb).roSite (h.finEnv hpre htb).appRo
    (h.appFixed hpre htb PS hol hra) hL (h.slotsOffLive hpre htb) hs.la wMask hs.ra (h.wEnd hcut.head)
    rsTot rsP hs.rows hhdr F C St (h.stepsApart hcut.head hhdr) O (h.blkLine hhdr hlo)
    (h.quietBase hhdr (fun i hi ↦ (PS.tls i hi).2.1) hlo hsrc) (fun _ hw ↦ h.appRowSet hw)
    h.rowsNw (fun _ hw ↦ h.appSfBlks hw hhdr (fun i hi ↦ (PS.tls i hi).2.1) hlo)
    (fun _ hB hw ↦ h.appBs hhdr (fun i hi ↦ (PS.tls i hi).2.1) hlo hcut.head hB hw)
    (fun _ hB hw ↦ h.appVecs hcut.head hB hw)
    (fun _ hB hr ↦ h.appOffs hcut.head hB hr.owords hr.op hr.ol hr.srcRows)
    (fun _ hB hw ↦ h.appPool hw hhdr hB (h.poolBlks PS hEr)) N

/-- **`finish` from `AtFin`** (`L567` to `L752`): under `finish_spec`'s contracts, with `FinishPre`
from `AtFin.finishPre`, the machine stops or reaches `FinishPost`. -/
theorem AtFin.finish (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k) (hdk : DfKept)
    (h : AtFin c s t yp p n es' bl own σ tb st) {it base : BitVec 64} {L : Nat}
    {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop}
    (hcut : SegRun.AtCut c.plan yp p (Pass.bs n c.threads) c.R it base c.ma c.ra L c.threads fx sb
      st.data.dmem)
    (hpre : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (htb : OffTable tb finishRoRegions) (hchain : c.R.toNat + 1048 ≤ 2 ^ 63)
    {Sw Sd Sa Sr Sm Sap Sf : Nat} (hwake : FutexWakeSpec Sw) {cell : BitVec 64} {off : Nat}
    (hdrain : DrainSpecRaceFree c.rt Sd cell off) {kf kc : Nat}
    (htrF : Placed ProverX64V3Clmul.Execute.ExecuteRunClosure02.code kf)
    (htrC : Placed ProverX64V3Clmul.Execute.FinishClosure2Closure0.code kc) (hS : 208 ≤ Sd)
    (halloc : RustAllocSpec c.rt Sa) (hres : ReserveSpecFor coreReserveSym 200 8 true c.rt Sr)
    (hcpy : MemcpySpec Sm) {tbk : BitVec 64}
    (happ : ProverX64V3Clmul.Trace.Append.RowSetAppendSpec c.rt Sap Sw Sd tbk) (hfree : FreeSpec c.rt Sf)
    {seg : Nat → BitVec 64} {w0 : Nat} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {h0 hc : VecHdr} {len0 P : Nat} {B0 : List UInt8}
    {ln : Nat → BitVec 64} {nl : Nat → Nat}
    (PS : PoolSite c.threads it cell w0 σ tbs off lines st.data.dmem)
    (hL : TlsLayout c.threads it cell tbs off)
    (hol : ProverX64V3Clmul.Runtime.OffLive σ c.threads it cell tbs off)
    (hra : ∀ q, InRange c.ra SegRun.runBytes q → ¬ ProverX64V3Clmul.Runtime.Statics q ∧ ¬ InRange cell 8 q)
    (hEr : 2 ≤ c.threads → ∀ pp wq, PoolAt pp wq c.threads st.data.dmem →
      ∀ q, PoolMem pp wq c.threads st.data.dmem q → c.E.reads (c.virt st.data.dmem) q)
    (hhdr : VecHdrAt st.data.dmem c.la h0 len0) (hcnt : VecHdrAt st.data.dmem (c.ra + 24#64) hc P)
    (F : FixRest (finS c) Sw Sd c.R it cell base L c.threads σ tbs off lines fx sb st.data.dmem)
    (C : CntRest (finS c) Sa c.R it base c.ra hc.ptr seg L P c.threads σ tbs off lines cell
      st.data.dmem)
    (St : StepsSite σ st.data.dmem h0 len0 B0) (O : OutsSite base L ln nl c.la h0 st.data.dmem)
    (hsrc : SrcIn own L ln nl) (hlo : LinesOffLv c.threads lines (bl ++ own))
    (N : FinRest (finS c) Sw Sd Sr Sm Sap Sf c.R it cell base c.ra hc.ptr seg L P c.threads σ tbs off
      lines fx c.la h0 len0 ln nl tbk (c.ra + 48#64) own st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ FinishPost c.k c.rt (finS c) Sw Sd Sa Sr Sm Sap
      c.R it cell base c.ra hc.ptr seg L P c.threads w0 σ tbs off lines fx c.la h0 len0 B0 ln nl tbk
      st.data.dmem st') st :=
  finish_spec hp hdk hwake hdrain htrF htrC hS halloc hres hcpy happ hfree
    (h.finishPre hcut hpre htb hchain PS hL hol hra hEr hhdr hcnt F C St O hsrc hlo N) h.base.at'.1
    h.base.at'.2 h.base.df

end

end

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.finishPre
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.finish

end ProverX64V3Clmul.Execute.SegRun.Top
