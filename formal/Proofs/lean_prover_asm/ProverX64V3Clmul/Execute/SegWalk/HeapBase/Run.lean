module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Descend
public import ProverX64V3Clmul.Execute.SegWalk.OnStep
public import ProverX64V3Clmul.Execute.SegWalk.Callees

/-!
# `heap_base::<Segment>` (x86-64): the call and its run

`Ctx`: the call (`m0`, its runtime `σ`, the machine `s` in the tables `h`, `TABLE`'s blocks
`tb`), with `T` bytes of stack for its callees (`T + 80` for the call: the six pushes, 24 bytes of
locals and a callee's return address). `Ctx.Pre` is `HeapBaseSpec`'s precondition with the result's
72 bytes off `TABLE` and the static empty groups (`OutFar`).

`Body c σ' h' s' tb' st`: at the body (RSP 72 below the entry's), R12 the segment, R14 the result,
the pushes and the return address in place; the run from `m0` a `SegStep` with the call's stack to
the machine `s'` in the tables `h'`; on the machine with `T + 8` bytes of stack.

- `Ctx.Pre.stack0`: a byte of the call's stack is data memory, none of the runtime's or the
  segment's blocks';
- `Body.then`: a step from the body (its writes on the call's stack) extends the run;
- `Body.finish`: the result written at the return: `SegCallPost` of the machine `s'`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame toNat_sub_of_le not_inRange_of_apart' scratchRet_iff
  not_isNone_of_isSome)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

@[expose] public section

/-- **The result off `TABLE` and the static empty groups**, the facts `HeapBaseSpec`'s precondition
lacks (to be added to the contract). -/
def OutFar [Kraken.Labels] (tb : Option GPowHdr) (h : SegHdrs) (out : BitVec 64) : Prop :=
  OffTable tb [(out, faultBytes)] ∧ ∀ c ∈ emptyCtrls h, Apart out faultBytes c 16

/-- **`HeapBaseSpec` with `OutFar` in its precondition.** -/
def HeapBaseSpecX [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h (s : SegMem GPow) pg pgt ga n gh tb, SpecOrStop (Kraken.label! heapBaseLabel)
    (fun m ↦ (SegCallPre rt S σ (reg m .rsi) h s pg pgt ga n gh tb m ∧
      OutOk σ m S (reg m .rdi) faultBytes ∧
      ∀ r ∈ segRegions (reg m .rsi) ga pgt n pg h gh s.mem.g, Apart (reg m .rdi) faultBytes r.1 r.2) ∧
      OutFar tb h (reg m .rdi))
    (fun m m' ↦
      let post (s' : SegMem GPow) (ret : MachineData → Prop) :=
        SegCallPost rt S σ (reg m .rsi) h s pg pgt ga n gh tb s' (InRange (reg m .rdi) faultBytes)
          (fun _ ↦ ret) m m'
      match ProverAsm.Model.Execute.heapBaseS (M := SegMem GPow) (u32Arg m .rdx) s with
      | .ok (b, s') => post s' fun m' ↦
          WordAt m'.dmem (reg m .rdi) 4 (2 ^ 32 - 1) ∧ WordAt m'.dmem (reg m .rdi + 4#64) 4 b
      | .error _ => ∃ s', s'.seg.rows = s.seg.rows ∧
          post s' fun m' ↦ ∃ t, WordAt m'.dmem (reg m .rdi) 4 t ∧ (t = 2 ∨ t = 3))

/-- The call. -/
structure Ctx where
  rt : Runtime
  T : Nat
  σ : RtState
  h : SegHdrs
  s : SegMem GPow
  pg : Nat → BitVec 64
  pgt : BitVec 64
  ga : BitVec 64
  n : Nat
  gh : GPowHdr
  tb : Option GPowHdr
  m0 : MachineData

namespace Ctx

variable (c : Ctx)

/-- The call's stack. -/
abbrev S : Nat := c.T + 80
/-- The segment. -/
abbrev sa : BitVec 64 := reg c.m0 .rsi
/-- The result. -/
abbrev out : BitVec 64 := reg c.m0 .rdi
/-- The entry's RSP. -/
abbrev R : BitVec 64 := rspOf c.m0
/-- The cell. -/
abbrev cell : Nat := u32Arg c.m0 .rdx

/-- **The call's precondition.** -/
def Pre [Kraken.Labels] : Prop :=
  (SegCallPre c.rt c.S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.m0 ∧
    OutOk c.σ c.m0 c.S c.out faultBytes ∧
    ∀ r ∈ segRegions c.sa c.ga c.pgt c.n c.pg c.h c.gh c.s.mem.g, Apart c.out faultBytes r.1 r.2) ∧
    OutFar c.tb c.h c.out

end Ctx

/-- The pushed registers: their distances below the entry's RSP. -/
def pushed : List (Nat × Reg64) :=
  [(8, .rbp), (16, .r15), (24, .r14), (32, .r13), (40, .r12), (48, .rbx)]

/-- **At the body**: RSP 72 below the entry's, R12 the segment, R14 the result, the direction flag
clear; the pushes and the return address in place; the run from the entry a step to the machine
`s'` in the tables `h'`, writing only the call's stack; on the machine `s'` with `T + 8` bytes of
stack; its own cells and rows the entry's. -/
structure Body [Kraken.Labels] (c : Ctx) (σ' : RtState) (h' : SegHdrs) (s' : SegMem GPow)
    (tb' : Option GPowHdr) (st : MachineData) : Prop where
  rsp : rspOf st = c.R - 72#64
  sa : reg st .r12 = c.sa
  out : reg st .r14 = c.out
  df : st.df = false
  saves : ∀ y ∈ pushed, WordAt st.dmem (c.R - BitVec.ofNat 64 y.1) 8 (reg c.m0 y.2).toNat
  retA : ∀ i < 8, st.dmem.get? (c.R + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.R + BitVec.ofNat 64 i)
  step : SegStep c.rt c.S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb (scratch c.m0 c.S) σ' h' s'
    tb' c.m0 st
  on : SegOn c.rt (c.T + 8) σ' c.sa h' s' c.pg c.pgt c.ga c.n c.gh tb' st
  own : s'.seg.own = c.s.seg.own

end

public section

variable [Kraken.Labels] {c : Ctx}

namespace Ctx.Pre

variable (P : c.Pre)
include P

theorem call : SegCallPre c.rt c.S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.m0 := P.1.1
theorem outOk : OutOk c.σ c.m0 c.S c.out faultBytes := P.1.2.1
theorem outSeg : ∀ r ∈ segRegions c.sa c.ga c.pgt c.n c.pg c.h c.gh c.s.mem.g,
    Apart c.out faultBytes r.1 r.2 := P.1.2.2
theorem outTable : OffTable c.tb [(c.out, faultBytes)] := P.2.1
theorem outEmpty : ∀ e ∈ emptyCtrls c.h, Apart c.out faultBytes e 16 := P.2.2

theorem T80 : c.S ≤ c.R.toNat := P.call.rt.1.1
theorem top : c.R.toNat + 8 ≤ 2 ^ 64 := P.call.rt.1.2.1

/-- **A byte of the call's stack**: data memory, none of the runtime's or the segment's blocks'. -/
theorem stack0 {p : BitVec 64} (hp : scratchRet c.m0 c.S p) :
    (c.m0.dmem.get? p).isSome ∧ ¬ c.σ.own p ∧ ¬ InRegions c.h.blocks p := by
  have O := P.call.toSegOn
  have hst := O.rt.1
  have hnwS : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := stack_noWrap hst
  refine ⟨mapped_byte hst.2.2 hp, O.rt.2.2.2.1 p hp, fun ⟨b, hb, hpb⟩ ↦ ?_⟩
  have hbR := mem_segRegions (sa := c.sa) (ga := c.ga) (pgt := c.pgt) (n := c.n) (pg := c.pg)
    (gh := c.gh) (t := c.s.mem.g) hb
  exact not_inRange_of_apart' (O.held.disj.1 b hbR) hnwS (O.stack b hbR) hpb hp

/-- A byte of the result: data memory, none of the runtime's, the segment's blocks' or a GOT
slot's. -/
theorem out0 {p : BitVec 64} (hp : InRange c.out faultBytes p) :
    (c.m0.dmem.get? p).isSome ∧ ¬ c.σ.own p ∧ ¬ InRegions c.h.blocks p := by
  obtain ⟨hm, hnw, hno, -, -⟩ := P.outOk
  refine ⟨mapped_byte hm hp, hno p ⟨_, List.mem_singleton_self _, hp⟩, fun ⟨b, hb, hpb⟩ ↦ ?_⟩
  have hbR := mem_segRegions (sa := c.sa) (ga := c.ga) (pgt := c.pgt) (n := c.n) (pg := c.pg)
    (gh := c.gh) (t := c.s.mem.g) hb
  exact not_inRange_of_apart' hnw (P.call.held.disj.1 b hbR) (P.outSeg b hbR) hp hpb

end Ctx.Pre

variable {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow} {tb1 : Option GPowHdr}
  {st : MachineData}

/-- **A step from the body extends the run**: its writes on the call's stack, the own cells kept. -/
theorem Body.then (P : c.Pre) (B : Body c σ1 h1 s1 tb1 st) {S1 : Nat} {W : BitVec 64 → Prop}
    {σ2 : RtState} {h2 : SegHdrs} {s2 : SegMem GPow} {tb2 : Option GPowHdr} {st2 : MachineData}
    (hs : SegStep c.rt S1 σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 W σ2 h2 s2 tb2 st st2)
    (hW : ∀ p, W p → scratch c.m0 c.S p) :
    SegStep c.rt c.S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb (scratch c.m0 c.S) σ2 h2 s2 tb2
      c.m0 st2 :=
  (SegStep.trans P.call.rt.2.2.1 P.call.held.live B.step hs B.own fun _ hp _ ↦ P.stack0 hp).mono
    fun p hp ↦ hp.elim id (hW p)

/-- **The result written at the return**: from the body, memory changed only in the result's 72
bytes, the callee-saved registers the entry's, the direction flag clear: the call's
`SegCallPost` of the machine `s1`. -/
theorem Body.finish (P : c.Pre) (B : Body c σ1 h1 s1 tb1 st) {st' : MachineData}
    (hk : Kept st.dmem st'.dmem) (hw : SameOutside st.dmem st'.dmem (InRange c.out faultBytes))
    (hsv : ∀ r, calleeSaved r = true → st'.regs.get64 r = c.m0.regs.get64 r) (hdf : st'.df = false)
    {ret : SegHdrs → MachineData → Prop} (hret : ∀ h', ret h' st') :
    SegCallPost c.rt c.S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb s1
      (InRange c.out faultBytes) ret c.m0 st' := by
  obtain ⟨hmo, hnwo, hnoo, hgoto, -⟩ := P.outOk
  have H0 := P.call.held
  have hpos : 0 < faultBytes := by decide
  have hseg := B.step.apart_regions H0 hnwo hpos hmo
    (fun i hi ↦ hnoo _ ⟨_, List.mem_singleton_self _, ProverX64V3Clmul.Hints.inRange_off0 hi⟩)
    P.outSeg
  have hoff : OffTable tb1 [(c.out, faultBytes)] :=
    OffTable.of_step B.step hnwo hpos hmo (fun _ hp ↦ (P.out0 hp).2.1) (fun _ hp ↦ (P.out0 hp).2.2)
      P.outTable
  have H1 := B.step.held
  -- The result is none of the machine's footprint.
  have hfoot : ∀ p, Foot c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 p → ¬ InRange c.out faultBytes p := by
    intro p hp hq
    rcases hp with ⟨x, hx, hin⟩ | (hin | ⟨x, hx, b, hb, hin⟩) | ⟨e, he, hin⟩
    · exact not_inRange_of_apart' hnwo (H1.disj.1 x hx) (hseg x hx) hq hin
    · exact not_inRange_of_apart' hnwo H1.table.2.1 (hoff _ List.mem_cons_self).1 hq hin
    · have ht := H1.table
      rw [hx] at ht
      exact not_inRange_of_apart' hnwo (ht.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb))
        ((hoff _ List.mem_cons_self).2 x hx b hb) hq hin
    · exact not_inRange_of_apart' hnwo (H1.empty e he).1 (P.outEmpty e (B.step.empty e he)) hq hin
  have hown1 : ∀ p, InRange c.out faultBytes p → ¬ σ1.own p := fun p hp ho ↦ by
    obtain ⟨hm, hno, hbl⟩ := P.out0 hp
    rcases B.step.own ho with h' | h' | h'
    · exact hno h'
    · exact not_isNone_of_isSome hm h'
    · exact hbl h'
  have hs2 : SegStep c.rt (c.T + 8) σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1
      (InRange c.out faultBytes) σ1 h1 s1 tb1 st st' :=
    SegStep.of_writes B.on.rt.2.1 B.on.rt.2.2.1 B.on.rt.2.2.2.2.1 H1.live hk hw
      (fun _ hp ↦ .inr hp) hown1 (fun l hl i hi hp ↦ hgoto l hl i hi hp)
      (H1.agree hk fun p hp ↦ hw p (hfoot p hp)) rfl
  have hs := SegStep.trans P.call.rt.2.2.1 P.call.held.live B.step hs2 B.own
    fun _ hp _ ↦ P.stack0 hp
  exact hs.post ⟨fun r hr ↦ hsv r hr, hs.frame.1⟩ hdf (fun _ hp ↦ hp) (hret _)

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
