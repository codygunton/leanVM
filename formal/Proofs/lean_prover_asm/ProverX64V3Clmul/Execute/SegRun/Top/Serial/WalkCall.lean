module

public import ProverX64V3Clmul.Execute.SegRun.WriteSafe
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Elf.X64.Sym.Cfg.Call2
/-!
# `segments::run`'s calls of `walk::<Mem>` (x86-64)

Part (a) calls `walk(plan, m, run, steps, stop)` four times (directives 55, 97, 372, 1133), each from
the frame with RSP `R` (`Ctx.R`): RDI the result's 104 bytes in the frame at `R + 1024`, RSI the
plan, RDX, RCX, R8 the objects, R9 the `Stop` at `R + 1744` in the frame; at the callee's entry RSP is
the frame's base `R - 8` (the return address there). `CallAt c m` is that machine.

`walkPre_of`: at such a call, `segments::run`'s precondition on the entry's machine with the current
memory (`SegRunPre` at `c.virt`) gives `walk::<Mem>`'s (`WalkMemPre`). The callee's stack,
`S + walkFrame` bytes below the frame's base, ends where `segments::run`'s ends (`segRunFrame` is
`2448 + walkFrame`), and the frame lies in `segments::run`'s stack (`InStack`): what `SegRunPre` says
apart from `segments::run`'s stack is apart from the callee's and from the result and the stop.
The frame is apart from every live block (`StackOffLive`, `hsl`). `SegRunPre` does not say that the
cells' and pcs' counts are the steps' (`WalkMemPre.cnts`): the call takes it (`hcnts`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Plan)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre segRunFrame)
open ProverX64V3Clmul.Execute.SegRun (walkResBytes runBytes)
open ProverX64V3Clmul.Hints

/-- `omega` with `2 ^ 64` generalized (rule 34: `omega` must not see the literal). -/
macro "omega64" : tactic => `(tactic| (generalize (2 : Nat) ^ 64 = N at *; omega))

@[expose] public section

/-- The frame's base: the callee's return slot, `8` below RSP in the body. -/
def frameBase [Kraken.Labels] (c : Ctx) : BitVec 64 := c.R - 8#64

/-- **At a call of `walk::<Mem>`** from `segments::run`'s body: RSP the frame's base (the return
address pushed), the arguments in place, the direction flag clear. -/
structure CallAt [Kraken.Labels] (c : Ctx) (m : MachineData) : Prop where
  rsp : rspOf m = frameBase c
  rdi : reg m .rdi = Ctx.R c + 1024#64
  rsi : reg m .rsi = c.pl
  rdx : reg m .rdx = c.ma
  rcx : reg m .rcx = c.ra
  r8 : reg m .r8 = c.la
  r9 : reg m .r9 = Ctx.R c + 1744#64
  df : m.df = false

/-- `segments::run`'s stack, from the entry: `S + segRunFrame` bytes below its RSP and the return
address. -/
def InStack [Kraken.Labels] (c : Ctx) (p : BitVec 64) : Prop := scratchRet c.m0 (c.S + segRunFrame) p

end

/-! ## The stacks as numbers -/

public section
variable [Kraken.Labels] {c : Ctx}

theorem virt_rsp (d : DataMem) : rspOf (c.virt d) = rspOf c.m0 := rfl

theorem virt_reg (d : DataMem) (r : Reg64) : reg (c.virt d) r = reg c.m0 r := rfl

theorem scratchRet_virt (d : DataMem) {n : Nat} {p : BitVec 64} :
    scratchRet (c.virt d) n p ↔ scratchRet c.m0 n p := Iff.rfl

omit [Kraken.Labels] in
theorem srf_eq : segRunFrame = 5136 := rfl

omit [Kraken.Labels] in
theorem wf_eq : walkFrame = 2688 := rfl

/-! ## Arithmetic without `2 ^ 64` (rule 34: `omega` must not see the literal) -/

omit [Kraken.Labels] in
theorem nat_sub_add_le {s t N : Nat} (h : t ≤ s) (h2 : s + 8 ≤ N) : s - t + (t + 8) ≤ N := by
  omega

omit [Kraken.Labels] in
theorem wf_le_srf (S : Nat) : S + walkFrame + 8 ≤ S + segRunFrame + 8 :=
  Nat.add_le_add_right (Nat.add_le_add_left (by decide) S) 8

omit [Kraken.Labels] in
theorem nat_sub_add_le' {s S N : Nat} (h : S + segRunFrame ≤ s) (h2 : s + 8 ≤ N) :
    s - (S + segRunFrame) + (S + walkFrame + 8) ≤ N :=
  calc s - (S + segRunFrame) + (S + walkFrame + 8)
      ≤ s - (S + segRunFrame) + (S + segRunFrame + 8) := Nat.add_le_add_left (wf_le_srf S) _
    _ = s + 8 := by rw [← Nat.add_assoc, Nat.sub_add_cancel h]
    _ ≤ N := h2

omit [Kraken.Labels] in
theorem nat_stack_iff {s t q : Nat} (h : t ≤ s) :
    s - t ≤ q ∧ q < s - t + (t + 8) ↔ s - t ≤ q ∧ q < s + 8 := by
  omega

omit [Kraken.Labels] in
theorem nat_callee_iff {s S q : Nat} (h : S + segRunFrame ≤ s) :
    s - (S + segRunFrame) ≤ q ∧ q < s - (S + segRunFrame) + (S + walkFrame + 8) ↔
      s - (S + segRunFrame) ≤ q ∧ q < s - 2440 := by
  have := srf_eq; have := wf_eq; omega

omit [Kraken.Labels] in
theorem nat_apart_shrink {b x n S : Nat} (h : x + n ≤ b ∨ b + (S + segRunFrame + 8) ≤ x) :
    x + n ≤ b ∨ b + (S + walkFrame + 8) ≤ x :=
  h.imp_right fun h' => Nat.le_trans (Nat.add_le_add_left (wf_le_srf S) b) h'

/-- The stack's numbers: room for `segRunFrame` and the return address. -/
structure Nums [Kraken.Labels] (c : Ctx) : Prop where
  le : c.S + segRunFrame ≤ (rspOf c.m0).toNat
  top : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64

theorem Nums.of_stackOk {d : DataMem} (h : StackOk (c.virt d) (c.S + segRunFrame)) : Nums c :=
  ⟨h.1, h.2.1⟩

variable (hn : Nums c)
include hn

theorem Nums.le' : c.S + 5136 ≤ (rspOf c.m0).toNat := hn.le

theorem Nums.R_toNat : (Ctx.R c).toNat = (rspOf c.m0).toNat - 2440 := by
  have := hn.le'
  exact ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (r := rspOf c.m0) (S := 2440) (by omega64)

theorem Nums.fb_toNat : (frameBase c).toNat = (rspOf c.m0).toNat - 2448 := by
  have := hn.le'
  have hR := hn.R_toNat
  unfold frameBase
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (r := Ctx.R c) (S := 8) (by omega64), hR]
  omega64

/-- A frame offset `o < 2448` from `R`, as a number. -/
theorem Nums.R_add {o : Nat} (ho : o < 2448) :
    (Ctx.R c + BitVec.ofNat 64 o).toNat = (rspOf c.m0).toNat - 2440 + o := by
  have := hn.le'
  have := hn.top
  rw [toNat_add_ofNat _ _ (by rw [hn.R_toNat]; omega64), hn.R_toNat]

/-- The base of `segments::run`'s stack, as a number. -/
theorem Nums.base_toNat :
    (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)).toNat =
      (rspOf c.m0).toNat - (c.S + segRunFrame) :=
  ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hn.le

/-- **The callee's stack ends where `segments::run`'s does.** -/
theorem Nums.callee_base {m : MachineData} (hr : rspOf m = frameBase c) :
    rspOf m - BitVec.ofNat 64 (c.S + walkFrame) = rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame) := by
  have := hn.le'
  have hf : c.S + walkFrame ≤ (rspOf m).toNat := by
    rw [hr, hn.fb_toNat]; show c.S + 2688 ≤ _; omega64
  apply BitVec.eq_of_toNat_eq
  rw [hn.base_toNat, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hf, hr, hn.fb_toNat]
  show _ - (c.S + 2688) = _ - (c.S + 5136)
  omega64

/-- `segments::run`'s stack, as an interval. -/
theorem Nums.inStack_iff {p : BitVec 64} :
    InStack c p ↔ (rspOf c.m0).toNat - (c.S + segRunFrame) ≤ p.toNat ∧
      p.toNat < (rspOf c.m0).toNat + 8 := by
  have hb := hn.base_toNat
  have hnw : (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)).toNat + (c.S + segRunFrame + 8) ≤
      2 ^ 64 := by rw [hb]; exact nat_sub_add_le hn.le hn.top
  unfold InStack scratchRet
  rw [inRange_iff hnw, hb]
  exact nat_stack_iff hn.le

/-- The callee's stack, as an interval: below the frame's top. -/
theorem Nums.calleeStack_iff {m : MachineData} (hr : rspOf m = frameBase c) {p : BitVec 64} :
    scratchRet m (c.S + walkFrame) p ↔ (rspOf c.m0).toNat - (c.S + segRunFrame) ≤ p.toNat ∧
      p.toNat < (rspOf c.m0).toNat - 2440 := by
  have hb := hn.base_toNat
  have hnw : (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)).toNat + (c.S + walkFrame + 8) ≤
      2 ^ 64 := by rw [hb]; exact nat_sub_add_le' hn.le hn.top
  unfold scratchRet
  rw [hn.callee_base hr, inRange_iff hnw, hb]
  exact nat_callee_iff hn.le

/-- The callee's stack is in `segments::run`'s. -/
theorem Nums.inStack_of_callee {m : MachineData} (hr : rspOf m = frameBase c) {p : BitVec 64}
    (h : scratchRet m (c.S + walkFrame) p) : InStack c p := by
  rw [hn.calleeStack_iff hr] at h
  rw [hn.inStack_iff]
  omega64

/-- The bytes `R + o` to `R + o + n`, a window of the frame. -/
theorem Nums.inRange_R {o n : Nat} (ho : o < 2448) (hon : o + n ≤ 2448) {p : BitVec 64} :
    InRange (Ctx.R c + BitVec.ofNat 64 o) n p ↔ (rspOf c.m0).toNat - 2440 + o ≤ p.toNat ∧
      p.toNat < (rspOf c.m0).toNat - 2440 + o + n := by
  have := hn.le'
  have := hn.top
  rw [inRange_iff (by rw [hn.R_add ho]; omega64), hn.R_add ho]

/-- A frame window is on `segments::run`'s stack. -/
theorem Nums.inStack_of_R {o n : Nat} (ho : o < 2448) (hon : o + n ≤ 2448) {p : BitVec 64}
    (h : InRange (Ctx.R c + BitVec.ofNat 64 o) n p) : InStack c p := by
  have := hn.le'
  rw [hn.inRange_R ho hon] at h
  rw [hn.inStack_iff]
  show _ - (c.S + 5136) ≤ _ ∧ _
  omega64

/-- A frame window past RSP is not on the callee's stack. -/
theorem Nums.not_callee_of_R {m : MachineData} (hr : rspOf m = frameBase c) {o n : Nat}
    (ho : o < 2448) (hon : o + n ≤ 2448) {p : BitVec 64}
    (h : InRange (Ctx.R c + BitVec.ofNat 64 o) n p) : ¬scratchRet m (c.S + walkFrame) p := by
  have := hn.le'
  rw [hn.inRange_R ho hon] at h
  rw [hn.calleeStack_iff hr]
  show ¬(_ - (c.S + 5136) ≤ _ ∧ _)
  omega64

/-- **What is apart from `segments::run`'s stack is apart from the callee's.** -/
theorem Nums.apart_callee {m : MachineData} (hr : rspOf m = frameBase c) {a : BitVec 64} {n : Nat}
    (h : Apart a n (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8)) :
    Apart a n (rspOf m - BitVec.ofNat 64 (c.S + walkFrame)) (c.S + walkFrame + 8) := by
  rw [hn.callee_base hr]
  unfold Apart at h ⊢
  exact nat_apart_shrink h

/-- A byte of a range apart from `segments::run`'s stack, not wrapping, is not on it. -/
theorem Nums.not_inStack {a : BitVec 64} {n : Nat} (hnw : NoWrap a n)
    (h : Apart a n (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8))
    {p : BitVec 64} (hp : InRange a n p) : ¬InStack c p := by
  have := hn.le
  rw [inRange_iff hnw] at hp
  rw [hn.inStack_iff]
  unfold Apart at h
  rw [hn.base_toNat] at h
  rw [srf_eq] at h this ⊢
  omega64

end

/-! ## Bytes of the frame and of the stack -/

public section
variable [Kraken.Labels] {c : Ctx} (hn : Nums c)
include hn

omit hn in
/-- A byte of `segments::run`'s stack is data memory, as `StackOk` maps it. -/
theorem Nums.mapped_of_inStack {d : DataMem} (hs : StackOk (c.virt d) (c.S + segRunFrame))
    {p : BitVec 64} (hp : InStack c p) : (d.get? p).isSome := by
  obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Execute.SegRun.inRange_addr hp
  exact hs.2.2 i hi

/-- A frame window is data memory. -/
theorem Nums.mapped_R {d : DataMem} (hs : StackOk (c.virt d) (c.S + segRunFrame)) {o n : Nat}
    (ho : o < 2448) (hon : o + n ≤ 2448) : Mapped d (Ctx.R c + BitVec.ofNat 64 o) n := fun _ hi =>
  Nums.mapped_of_inStack hs (hn.inStack_of_R ho hon (inRange_of_lt _ hi))

/-- A frame window does not wrap. -/
theorem Nums.noWrap_R {o n : Nat} (ho : o < 2448) (hon : o + n ≤ 2448) :
    NoWrap (Ctx.R c + BitVec.ofNat 64 o) n := by
  have := hn.le'
  have := hn.top
  unfold NoWrap
  rw [hn.R_add ho]
  omega64

/-- A frame window is apart from `n` bytes none of which is on `segments::run`'s stack. -/
theorem Nums.apart_R {o k : Nat} (ho : o < 2448) (hok : o + k ≤ 2448) (hk : 0 < k) {b : BitVec 64} {n : Nat}
    (hpos : 0 < n) (hb : ∀ i < n, ¬InStack c (b + BitVec.ofNat 64 i)) :
    Apart (Ctx.R c + BitVec.ofNat 64 o) k b n :=
  apart_of_bytes hk hpos fun i hi hin => hb i hi (hn.inStack_of_R ho hok hin)

/-- **A read-only area of `segments::run`'s is one of the callee's.** -/
theorem Nums.constArea_callee {m : MachineData} (hr : rspOf m = frameBase c) {σ : RtState}
    {a : BitVec 64} {n : Nat} (h : ConstArea σ (c.virt m.dmem) (c.S + segRunFrame) a n) :
    ConstArea σ m (c.S + walkFrame) a n :=
  ⟨h.1, hn.apart_callee hr h.2.1, h.2.2⟩

end

/-! ## What the walk writes -/

public section
variable [Kraken.Labels] {c : Ctx}

/-- **The walk's writes at the call**: the result in the frame, or what `segments::run`'s own
callee would write (the objects and their blocks, as at `c.virt`). -/
theorem walkW_split {m : MachineData} (hc : CallAt c m) {bl : List Region} {p : BitVec 64}
    (h : WalkMem.WalkW m bl p) :
    InRange (Ctx.R c + BitVec.ofNat 64 1024) walkResBytes p ∨ WalkMem.WalkW (c.virt m.dmem) bl p := by
  obtain ⟨r, hr, hin⟩ := h
  simp only [List.cons_append, List.mem_cons] at hr
  rcases hr with rfl | rfl | rfl | rfl | hr
  · exact .inl (by rw [hc.rdi] at hin; exact hin)
  · exact .inr ⟨(c.ma, memBytes), by simp only [List.cons_append, List.mem_cons]; exact .inr (.inl rfl),
      by rw [hc.rdx] at hin; exact hin⟩
  · exact .inr ⟨(c.ra, runBytes), by
      simp only [List.cons_append, List.mem_cons]; exact .inr (.inr (.inl rfl)),
      by rw [hc.rcx] at hin; exact hin⟩
  · exact .inr ⟨(c.la, 24), by
      simp only [List.cons_append, List.mem_cons]; exact .inr (.inr (.inr (.inl rfl))),
      by rw [hc.r8] at hin; exact hin⟩
  · exact .inr ⟨r, by simp only [List.nil_append] at hr; simp [hr], hin⟩

end

/-! ## `walk::<Mem>`'s precondition -/

section
variable {α : Type} (a b c d e : α) (l : List α)
theorem mem2 : b ∈ [a, b, c, d, e] ++ l := by simp
theorem mem3 : c ∈ [a, b, c, d, e] ++ l := by simp
theorem mem4 : d ∈ [a, b, c, d, e] ++ l := by simp
theorem mem5 : e ∈ [a, b, c, d, e] ++ l := by simp
end

public section
variable [Host] {c : Ctx}

/-- **`walk::<Mem>`'s precondition at a call from `segments::run`**: `SegRunPre` for the objects'
state `x` on the entry's machine with the call's memory, the `Stop` at `R + 1744`. -/
theorem walkPre_of {σ : RtState} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {bl : List Region} {tb : Option GPowHdr} {stop : ProverAsm.Model.Execute.Stop} {m : MachineData}
    (hc : CallAt c m)
    (hp : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt m.dmem))
    (hstop : StopAtE m.dmem (Ctx.R c + 1744#64) stop)
    (hcnts : x.1.cnt = ProverAsm.Model.Trace.esCnt es ∧
      x.2.1.bytecodeCount = ProverAsm.Model.Trace.esBc es) :
    WalkMemPre c.K c.rt c.S σ c.plan c.prog x es stop bl tb m := by
  have hn : Nums c := Nums.of_stackOk hp.rt.1
  have hr := hc.rsp
  have hsf : segRunFrame = 5136 := rfl
  have hwf : walkFrame = 2688 := rfl
  have hres : walkResBytes = 104 := rfl
  have hle := hn.le'
  have htop := hn.top
  -- the frame's windows are on `segments::run`'s stack
  have hRes : ∀ {p}, InRange (Ctx.R c + BitVec.ofNat 64 1024) walkResBytes p → InStack c p :=
    fun h => hn.inStack_of_R (o := 1024) (n := 104) (by omega64) (by omega64) h
  -- a byte `segments::run`'s callee writes is off its stack
  have hVoff : ∀ {p}, WalkMem.WalkW (c.virt m.dmem) bl p → ¬InStack c p := fun h => (hp.wOk _ h).2.1
  have hown : ∀ {p}, InStack c p → ¬σ.own p := fun h => hp.rt.2.2.2.1 _ h
  refine
    { rt := ⟨⟨?_, ?_, ?_⟩, hp.rt.2.1, hp.rt.2.2.1, fun p h => hown (hn.inStack_of_callee hr h),
        hp.rt.2.2.2.2.1, fun l hl i hi h => hp.rt.2.2.2.2.2 l hl i hi (hn.inStack_of_callee hr h)⟩
      df := hc.df
      align := ?_
      stop := by rw [hc.r9]; exact hstop
      shared := by rw [hc.rsi, hc.rdx]; exact hp.shared
      planWF := hp.planWF
      ins := hp.ins
      readsOk := fun p h => ⟨(hp.readsOk p h).1, (hp.readsOk p h).2.1,
        fun hs => (hp.readsOk p h).2.2.1 (hn.inStack_of_callee hr hs), (hp.readsOk p h).2.2.2⟩
      counts := hp.counts
      empty := ?_
      objs := by rw [hc.rdx, hc.rcx, hc.r8]; exact hp.objs
      live := hp.live
      disj := ?_
      res := by rw [hc.rdi, hres]; exact hn.mapped_R hp.rt.1 (by omega64) (by omega64)
      jt := hp.jt
      wconsts := hp.wconsts
      roTable := hp.roTable
      constsTable := hp.constsTable
      ro := fun r hr' => ⟨(hp.ro r hr').1, (hp.ro r hr').2.1, hn.apart_callee hr (hp.ro r hr').2.2.1,
        (hp.ro r hr').2.2.2⟩
      stopOk := ?_
      objsMapped := by rw [hc.rdx, hc.rcx, hc.r8]; exact hp.objsMapped
      countsLen := by rw [hc.rcx]; exact hp.countsLen
      streamsLen := hp.streamsLen
      fpLt := hp.fpLt
      pos := hp.pos
      consts := ⟨⟨fun l hl => ⟨(hp.consts.1.1 l hl).1, (hp.consts.1.1 l hl).2.1,
          hn.constArea_callee hr (hp.consts.1.1 l hl).2.2⟩,
          ⟨hp.consts.1.2.1.1, ⟨hp.consts.1.2.1.2.1.1, hn.constArea_callee hr hp.consts.1.2.1.2.1.2⟩,
            hp.consts.1.2.1.2.2⟩,
          hn.constArea_callee hr hp.consts.1.2.2⟩, hp.consts.2.1,
        hn.constArea_callee hr hp.consts.2.2.1, hp.consts.2.2.2⟩
      cnts := hcnts
      table := ⟨hp.table.1, hn.apart_callee hr hp.table.2.1,
        fun hb hhb b hb' => hn.apart_callee hr (hp.table.2.2 hb hhb b hb')⟩
      wOk := ?_
      wGot := ?_
      errConsts := ?_ }
  · rw [hr, hn.fb_toNat]; omega64
  · rw [hr, hn.fb_toNat]; omega64
  · rw [hn.callee_base hr]; exact fun i hi => hp.rt.1.2.2 i (by omega64)
  · have ha : (rspOf c.m0).toNat % 16 = 8 := hp.align
    rw [hr, hn.fb_toNat]; omega64
  · -- the links' empty group, apart from the callee's regions as from `segments::run`'s
    refine ⟨fun ctrl h1 h2 => ?_, fun ctrl h1 h2 =>
      hp.empty.2 ctrl (by rw [hc.rdx] at h1; exact h1) (by rw [hc.rdx] at h2; exact h2)⟩
    rw [hc.rdx] at h1 h2
    obtain ⟨a1, a2, a3, a4, a5⟩ := hp.empty.1 ctrl h1 h2
    refine ⟨a1, a2, a3, a4, fun r hr' => ?_⟩
    simp only [List.cons_append, List.mem_cons] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | hr'
    · rw [hc.rdi, hres]
      exact Apart.symm' (hn.apart_R (o := 1024) (k := 104) (by omega64) (by omega64) (by omega64) (by omega64)
        fun i hi hin => hn.not_inStack a1 (a5 (stackRegion c.m0 (c.S + segRunFrame)) (mem5 _ _ _ _ _ _))
          (inRange_of_lt _ hi) hin)
    · rw [hc.rdx]; exact a5 _ (mem2 _ _ _ _ _ _)
    · rw [hc.rcx]; exact a5 _ (mem3 _ _ _ _ _ _)
    · rw [hc.r8]; exact a5 _ (mem4 _ _ _ _ _ _)
    · exact hn.apart_callee hr (a5 _ (mem5 _ _ _ _ _ _))
    · exact a5 _ (List.mem_append_right _ hr')
  · -- the result's window is apart from the objects and their blocks, which are off the stack
    obtain ⟨hnw, hpw⟩ := hp.disj
    have hpos : ∀ b ∈ ([(c.ma, memBytes), (c.ra, runBytes), (c.la, 24)] ++ bl : List Region),
        0 < b.2 := by
      intro b hb
      simp only [List.cons_append, List.mem_cons] at hb
      rcases hb with rfl | rfl | rfl | hb
      · show 0 < 768; omega64
      · show 0 < 288; omega64
      · show 0 < 24; omega64
      · exact hp.pos b (by simpa using hb)
    rw [hc.rdi, hc.rdx, hc.rcx, hc.r8]
    refine ⟨fun r hr' => ?_, ?_⟩
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · rw [hres]; exact hn.noWrap_R (by omega64) (by omega64)
      · exact hnw r (List.mem_cons_of_mem _ hr')
    · rw [List.cons_append, List.pairwise_cons] at hpw ⊢
      refine ⟨fun b hb => ?_, hpw.2⟩
      rw [hres]
      exact hn.apart_R (o := 1024) (k := 104) (by omega64) (by omega64) (by omega64) (hpos b hb) fun i hi =>
        hVoff ⟨b, List.mem_cons_of_mem _ hb, inRange_of_lt _ hi⟩
  · -- the stop's bytes: in the frame, past the callee's stack, none of what it writes
    rw [hc.r9]
    refine ⟨hn.mapped_R hp.rt.1 (o := 1744) (n := 24) (by omega64) (by omega64),
      hn.noWrap_R (by omega64) (by omega64),
      fun p hin => ⟨fun hw => ?_, hn.not_callee_of_R hr (by omega64) (by omega64) hin⟩⟩
    rcases walkW_split hc hw with h1 | h2
    · rw [hres, hn.inRange_R (by omega64) (by omega64)] at h1
      rw [hn.inRange_R (by omega64) (by omega64)] at hin
      omega64
    · exact hVoff h2 (hn.inStack_of_R (by omega64) (by omega64) hin)
  · -- what the walk writes: the result's window, or what `segments::run`'s callee would
    intro p hw
    rcases walkW_split hc hw with h1 | h2
    · have hs := hRes h1
      refine ⟨hown hs, hn.not_callee_of_R hr (o := 1024) (n := 104) (by omega64) (by omega64)
          (by rwa [hres] at h1), fun hk => (hp.readsOk p hk).2.2.1 hs,
        fun b hb _ hin => hn.not_inStack (hp.rt.2.2.1.2.2 b hb).2.1 (hp.stackLive b hb) hin hs,
        ?_, fun r hr' hin => hn.not_inStack (hp.ro r hr').2.1 (hp.ro r hr').2.2.1 hin hs,
        fun l hl hin => hn.not_inStack (hp.consts.1.1 l hl).2.2.1 (hp.consts.1.1 l hl).2.2.2.1 hin hs,
        fun hin => hn.not_inStack hp.consts.1.2.2.1 hp.consts.1.2.2.2.1 hin hs,
        fun hin => hn.not_inStack hp.consts.2.2.1.1 hp.consts.2.2.1.2.1 hin hs,
        fun hin => hn.not_inStack hp.consts.1.2.1.2.1.2.1 hp.consts.1.2.1.2.1.2.2.1 hin hs⟩
      rintro (hin | ⟨h, rfl, r, hr', hin⟩)
      · exact hn.not_inStack hp.table.1.2.1 hp.table.2.1 hin hs
      · obtain ⟨-, -, -, -, -, ⟨-, -, -, hdj, -⟩⟩ := hp.table.1
        exact hn.not_inStack (hdj.1 r (List.mem_cons_of_mem _ hr')) (hp.table.2.2 h rfl r hr') hin hs
    · obtain ⟨a, b, c', d', e, f, g, h', i', j', -⟩ := hp.wOk p h2
      exact ⟨a, fun hs => b (hn.inStack_of_callee hr hs), c', d', e, f, g, h', i', j'⟩
  · intro l hl i hi hw
    rcases walkW_split hc hw with h1 | h2
    · exact hp.rt.2.2.2.2.2 l hl i hi (hRes h1)
    · exact hp.wGot l hl i hi h2
  · obtain ⟨⟨hby, har⟩, hot, hrd⟩ := hp.errConsts
    refine ⟨⟨hby, fun r hr' => hn.constArea_callee hr (har r hr')⟩, hot,
      fun p hp' => ⟨fun hw => ?_, (hrd p hp').2⟩⟩
    rcases walkW_split hc hw with h1 | h2
    · obtain ⟨r, hr', hin⟩ := hp'
      exact hn.not_inStack (har r hr').1 (har r hr').2.1 hin (hRes h1)
    · exact (hrd p hp').1 h2

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
