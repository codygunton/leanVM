module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverAsm.Contract.Prove.HoldProve
public import ProverX64V3Clmul.Shim.Main
public import ProverX64V3Clmul.Shim.ProgramApart
public meta import ProverX64V3Clmul.Shim.Main
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.Shim.Cuts
import all ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts
public meta import ProverX64V3Clmul.Shim.Heap
public meta import ProverX64V3Clmul.Shim.Start

/-!
# From `leanvm_prover_prove`'s entry to `cpu::prove`'s, with bytes of the caller held

The entry's code from `start`'s return to `cpu::prove`'s entry (`AtCpuProve`), for an entry with a set `H` of held bytes
and blocks (`HoldEntry`), which are held there. A call that does not get there ends in `entry_spec`'s own `Final`. The
code before, with `start`'s call, is in `HoldStarted.lean`. The run of `cpu::prove` is not here: it dispatches, so it
does not leave `H` alone.

**Why the steps are done again.** The cuts of the entry's proof do not say which blocks are live. `Ctx.watch H Q`
is the same entry with a runtime whose invariant says it: no live block but those of `H.L` has a byte of `H.F`, those of
`H.L` are live, and the held bytes of the hole are unmapped. The steps from `start`'s return to the call of `cpu::prove`
(`started_ends`, `startOk_ends`, for any end past a bad input; `started_held`: those of `Shim/Started.lean`) run there, and each exit goes back to the entry's runtime
(`at_base`). The call of `cpu::prove` (`prove_call`, `Shim/Prove.lean`) is at the entry's runtime.
-/

namespace ProverAsm.Contract.Prove

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverX64V3Clmul.Shim

@[expose] public section

/-! ## The entry whose runtime says which blocks are live -/

/-- The entry `b` with the runtime that says what is live (`H.LiveOk`, and `Q` of the live blocks) and that the held
bytes of the hole are unmapped. -/
def _root_.ProverX64V3Clmul.Shim.Ctx.watch (b : Ctx) (H : HoldSet) (Q : List HeapBlock → Prop) : Ctx :=
  { b with rt := (b.rt.hold H.holes).watch fun σ ↦ H.LiveOk σ ∧ Q σ.live, σ₀ := b.σ₀.hold H.holes }

/-- The entry's objects that its code or its callees write or that the caller owns: the stack, the input's words, the
output's struct and its buffer. -/
def _root_.ProverX64V3Clmul.Shim.Ctx.callObjs (c : Ctx) : List (BitVec 64 × Nat) :=
  [(c.base - BitVec.ofNat 64 c.S, c.S + frameSize + 8), (c.inp, 192), (c.outp, 32), (c.buf, c.cap)]

/-- **`H` at the entry `b`**, whose input's areas are in `R`: held in the entry's memory, off its objects and the GOT
slots; the static data that `start` reads are data memory; and `R` has no held byte of the hole. -/
structure HoldEntry [Kraken.Labels] (b : Ctx) (H : HoldSet) (R : BitVec 64 → Prop) : Prop where
  mem : H.d₀ = b.m0.dmem
  held : Held H b.σ₀ b.m0.dmem
  objs : OffObjs H.F b.callObjs
  got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ H.F (gotAddr l + BitVec.ofNat 64 i)
  statics : ∀ r ∈ staticRegions, Mapped b.m0.dmem r.1 r.2
  areas : ∀ p, R p → H.F p → ¬ InHole p

section
variable [Host] {b c : Ctx} {H : HoldSet} {Q : List HeapBlock → Prop} {R : BitVec 64 → Prop} {x : Input}

/-- The hint map's jump table is one of `start`'s statics. -/
theorem hjt_static : (b.hjt, 64) ∈ staticRegions := by
  unfold staticRegions startRo
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))

/-- `g_pow`'s `TABLES` is one of `start`'s statics. -/
theorem tables_static : ProgramNew.tablesRegion ∈ staticRegions := by
  unfold staticRegions
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))

omit [Host] in
@[simp] theorem holes_live (σ : RtState) : (σ.hold H.holes).live = σ.live := by
  simp [RtState.hold, HoldSet.holes]

theorem holes_held {σ : RtState} {d : DataMem} (h : Held H σ d) : Held H.holes σ d where
  same q hq := h.same q hq.1
  mapped q hq hh := absurd hq.2 hh
  hole q hq := h.hole q hq.1
  own q hq hh := absurd hq.2 hh
  vis l hl _ i hi hq := by
    by_cases hL : l ∈ H.L
    · exact ((h.hid l hL).2.2 i hi).2 hq.2
    · exact h.vis l hl hL i hi hq.1
  hid l hl := by cases hl
  disj := h.disj
  threads := h.threads

theorem HoldEntry.mapped_off (K : HoldEntry b H R) {q : BitVec 64} (hm : (b.m0.dmem.get? q).isSome) :
    ¬ (H.F q ∧ InHole q) := fun h ↦ K.held.not_hole h.1 hm h.2

/-- **The entry's state at the watched runtime.** -/
theorem HoldEntry.hyp (K : HoldEntry b H R) (he : EntryBase b x R) :
    EntryBase (b.watch H Q) x R := by
  exact {
    input := he.input
    output := he.output
    stack := he.stack
    align := he.align
    df := he.df
    jt := he.jt
    noWrap := he.noWrap
    apart := he.apart
    notOwn := fun o ho i hi hx ↦ hx.elim (he.notOwn o ho i hi) fun hx ↦ by
      simp only [Ctx.objs, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl
      · exact K.objs (b.base - BitVec.ofNat 64 b.S, b.S + frameSize + 8) (by simp [Ctx.callObjs]) i hi hx.1
      · exact K.objs (b.inp, 192) (by simp [Ctx.callObjs]) i hi hx.1
      · exact K.objs (b.outp, 32) (by simp [Ctx.callObjs]) i hi hx.1
      · exact K.mapped_off (he.jt.1 i hi) hx
      · exact K.objs (b.buf, b.cap) (by simp [Ctx.callObjs]) i hi hx.1
    gotApart := he.gotApart
    hintsJt := he.hintsJt
    hintsJtApart := he.hintsJtApart
    hintsJtOwn := fun i hi hx ↦ hx.elim (he.hintsJtOwn i hi) (K.mapped_off (K.statics (b.hjt, 64) hjt_static i hi))
    hintsJtGot := he.hintsJtGot
    areas := fun p hp ↦
      have ⟨h1, h2, h3, h4⟩ := he.areas p hp
      ⟨h1, h2, h3, fun hx ↦ hx.elim h4 fun hx ↦ K.areas p hp hx.1 hx.2⟩
    got := gotSlots_hold he.got fun l hl i hi hq ↦ K.got l hl i hi hq.1
    gotStack := he.gotStack }

/-! ## Between the two runtimes -/

theorem rtNow_base (K : HoldEntry b H R) (hc : c = b.watch H Q) {σ : RtState} {d : DataMem} (h : RtNow c σ d) :
    ∃ r : RtState, σ = r.hold H.holes ∧ RtNow b r d ∧ (H.LiveOk r ∧ Q r.live) ∧ ∀ q, H.F q → InHole q →
      (d.get? q).isNone := by
  subst hc
  obtain ⟨⟨⟨r, rfl, h1, hH⟩, hX⟩, h2, h5, h8⟩ := h
  refine ⟨r, rfl, ⟨h1, liveApart_unhold h2 hH, (gotSlots_unhold h5 hH).1, fun a ho ↦ ?_⟩, ?_,
    fun q hq hh ↦ hH.isNone ⟨hq, hh⟩ hh⟩
  · rcases h8 a (.inl ho) with (hx | hx) | hx
    · exact .inl hx
    · exact .inr (K.held.isNone hx.1 hx.2)
    · exact .inr hx
  · exact ⟨⟨fun l hl ↦ holes_live r ▸ hX.1.1 l hl, fun l hl ↦ hX.1.2.1 l ((holes_live r).symm ▸ hl), hX.1.2.2⟩,
      holes_live r ▸ hX.2⟩

theorem rtNow_watch (K : HoldEntry b H R) {σ : RtState} {d : DataMem} (h : RtNow b σ d) (hX : H.LiveOk σ ∧ Q σ.live)
    (hh : ∀ q, H.F q → InHole q → (d.get? q).isNone) : RtNow (b.watch H Q) (σ.hold H.holes) d := by
  have hH : Held H.holes σ d := {
    same := fun q hq ↦ by
      rw [Option.isNone_iff_eq_none.mp (hh q hq.1 hq.2)]
      exact (Option.isNone_iff_eq_none.mp (K.held.hole q hq.1 hq.2)).symm
    mapped := fun q hq hn ↦ absurd hq.2 hn
    hole := fun q hq ↦ K.held.hole q hq.1
    own := fun q hq hn ↦ absurd hq.2 hn
    vis := fun l hl _ i hi hq ↦ by
      have h1 := (h.2.1.2.2 l hl).1 i hi
      exact isNone_not_some (hh _ hq.1 hq.2) h1
    hid := fun l hl ↦ by cases hl
    disj := h.2.1.2.1
    threads := hX.1.2.2 }
  exact ⟨⟨⟨σ, rfl, h.1, hH⟩,
    ⟨fun l hl ↦ (holes_live σ).symm ▸ hX.1.1 l hl, fun l hl ↦ hX.1.2.1 l (holes_live σ ▸ hl), hX.1.2.2⟩,
      (holes_live σ).symm ▸ hX.2⟩,
    liveApart_hold h.2.1 hH,
    gotSlots_hold h.2.2.1 fun l hl i hi hq ↦ K.got l hl i hi hq.1,
    fun a ho ↦ ho.elim (fun ho ↦ (h.2.2.2 a ho).imp_left .inl) fun ho ↦ .inl (.inr ho)⟩

variable {todo : List HeapBlock} {dh d : DataMem}

theorem todo_base (K : HoldEntry b H R) (hc : c = b.watch H Q) {r : RtState} (h : TodoOk c (r.hold H.holes) todo dh d) :
    TodoOk b r todo dh d := by
  subst hc
  refine ⟨h.1, fun l hl ↦ ⟨by simpa using (h.2 l hl).1, fun i hi ↦ ?_, (h.2 l hl).2.2⟩⟩
  rcases (h.2 l hl).2.1 i hi with (hx | hx) | hx
  · exact .inl hx
  · exact .inr (K.held.isNone hx.1 hx.2)
  · exact .inr hx

theorem rt_base (K : HoldEntry b H R) (hc : c = b.watch H Q) (h : Rt c todo dh d) : Rt b todo dh d := by
  obtain ⟨σ, hn, ht⟩ := h
  obtain ⟨r, rfl, hr, -⟩ := rtNow_base K hc hn
  exact ⟨r, hr, todo_base K hc ht⟩

/-- The held bytes of the hole are as at the entry. -/
theorem rt_held (K : HoldEntry b H R) (hc : c = b.watch H Q) (h : Rt c todo dh d) :
    ∀ q, H.F q → InHole q → d.get? q = b.m0.dmem.get? q := fun q hq hh ↦ by
  obtain ⟨σ, hn, -⟩ := h
  obtain ⟨-, -, -, -, hN⟩ := rtNow_base K hc hn
  rw [Option.isNone_iff_eq_none.mp (hN q hq hh), Option.isNone_iff_eq_none.mp (K.held.isNone hq hh)]

variable {PR : ProgramRepr} {r : Run}

theorem runOk_base (K : HoldEntry b H R) (hc : c = b.watch H Q) (hr : RunOk PR c x r)
    (h : Rt c (r.elems 0 ++ r.wb ++ r.bl) dh d) : RunOk PR b x r := by
  have hf : ∀ l ∈ r.bl ++ wBlocks r.dh r.wptr r.wlen r.wcap, FreshB b l := fun l hl ↦ by
    obtain ⟨σ, -, -, h2⟩ := rt_base K hc h
    rw [wBlocks_eq] at hl
    exact (h2 l (List.mem_append.mpr (List.mem_append.mp hl).symm)).2.1
  subst hc
  exact ⟨hr.encodes, hr.mainFrame, hr.areas, hr.start, hr.pbytes, hr.prog, hr.pslot, hr.pok, hr.pbl, hr.witness,
    hr.wlen, hr.wcap, hr.wptrLt, hr.shape, hf, hr.nodup⟩

theorem slot_base (hc : c = b.watch H Q) (h : SlotOk c x r) : SlotOk b x r := by
  subst hc
  exact ⟨h.prog, h.wcap, h.wptr, h.wlen, h.outp, h.pub⟩

/-- **A cut of the watched entry is one of the entry**, if the held bytes of the hole are as at the entry. -/
theorem at_base (hc : c = b.watch H Q) {A : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : At2 c.k c.m0 frameSize c.Out NoH A P g s (rtRel c.σ₀.own)) (hb : A.born = [])
    (hF : ∀ q, H.F q → InHole q → s.data.dmem.get? q = b.m0.dmem.get? q) (hP : P' g s.data) :
    At2 b.k b.m0 frameSize b.Out NoH A P' g s (rtRel b.σ₀.own) := by
  subst hc
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, KeptOff.rel fun p hp hm ↦ ?_, fun p hp ↦ ?_, fun r a n hr hn i hi ho ↦ ?_,
    fun r hr ↦ ?_, hP⟩
  · by_cases hf : H.F p ∧ InHole p
    · rw [hF p hf.1 hf.2]
      exact hm
    · exact hA.kept.off p (fun hx ↦ hp (hx.resolve_right hf)) hm
  · by_cases hf : H.F p ∧ InHole p
    · exact hF p hf.1 hf.2
    · refine hA.frame p fun hx ↦ hp (hx.imp_right (Or.imp_right (Or.imp_left (Or.imp_left ?_))))
      exact fun hx ↦ hx.resolve_right hf
  · exact hA.outer r a n hr hn i hi (ho.imp_left .inl)
  · rw [hb] at hr
    cases hr

/-- **A cut of the entry is one of the watched entry**, if the held bytes of the hole are unmapped there. -/
theorem at_watch {A : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : At2 b.k b.m0 frameSize b.Out NoH A P g s (rtRel b.σ₀.own)) (hb : A.born = [])
    (hF : ∀ q, H.F q → InHole q → (s.data.dmem.get? q).isNone) (hP : P' g s.data) :
    At2 (b.watch H Q).k (b.watch H Q).m0 frameSize (b.watch H Q).Out NoH A P' g s (rtRel (b.watch H Q).σ₀.own) := by
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, KeptOff.rel fun p hp hm ↦ hA.kept.off p (fun hx ↦ hp (.inl hx)) hm,
    fun p hp ↦ hA.frame p fun hx ↦ hp (hx.imp_right (Or.imp_right (Or.imp_left (Or.imp_left .inl)))),
    fun r a n hr hn i hi ho ↦ ?_, fun r hr ↦ ?_, hP⟩
  · rcases ho with (ho | ho) | ho
    · exact hA.outer r a n hr hn i hi (.inl ho)
    · exact isNone_not_some (hF _ ho.1 ho.2) (hA.wf.mapped r a n hr i hi)
    · exact hA.outer r a n hr hn i hi (.inr ho)
  · rw [hb] at hr
    cases hr

end

/-! ## `start` -/

section
variable [Host] {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {b c : Ctx} {x : Input}
  {H : HoldSet} {Q : List HeapBlock → Prop} {R : BitVec 64 → Prop} {r : Run}

/-- **What the steps after `start`'s call need**, at an entry that holds `H`: nothing of `start`. -/
structure HeldStarted (PR : ProgramRepr) (b : Ctx) (H : HoldSet) (x : Input) (R : BitVec 64 → Prop) : Prop where
  he : EntryBase b x R
  off : HoldEntry b H R
  hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k
  hfree : FreeSpec b.rt b.S
  hdrop : ProgramDropSpec PR b.rt b.S

/-- **The arguments of `cpu::prove`'s call** in the frame of the entry `b`: the result, the program and the public
input; and its return address, directive 75 of Prove. -/
structure AtSlots (b : Ctx) (m : MachineData) : Prop where
  ret : retOf m = Host.addrOf (b.k + 75)
  rsp : rspOf m = b.base
  res : reg m .rdi = b.base + BitVec.ofNat 64 48
  prog : reg m .rsi = b.base + BitVec.ofNat 64 424
  pub : reg m .r8 = b.base + BitVec.ofNat 64 376

/-- **What Prove itself checks of its arguments**: the rate is a `u32`, and a buffer that is not empty is not at the address `0`. Whether the rate is one of the four is `cpu::prove`'s check. -/
def ArgsOk (b : Ctx) (x : Input) : Prop := x.rho < 2 ^ 32 ∧ ¬ (b.cap ≠ 0 ∧ b.buf.toNat = 0)

/-- **The entry's own code changes no other byte**: in `d` each byte that was data memory at the entry `b` and not the runtime's, off the entry's stack, the output and its buffer, is as at
the entry. -/
def CodeSame (b : Ctx) (d : DataMem) : Prop :=
  ∀ q, (b.m0.dmem.get? q).isSome → ¬ b.σ₀.own q → ¬ InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) q → ¬ InRange b.outp 32 q → ¬ InRange b.buf b.cap q →
    d.get? q = b.m0.dmem.get? q

/-- Each live block is one of the entry's, or made of bytes that were the runtime's or unmapped there. -/
def NewOrOld (b : Ctx) (l : List HeapBlock) : Prop := ∀ c ∈ l, c ∈ b.σ₀.live ∨ FreshB b c

/-- **Prove's own frame at the call of `cpu::prove`** at `st`, from the entry `b`: the cut before the call, the leaf to the call, and the runtime at `σ` with the blocks that Prove gives back later.
`prove_back` goes on from it at the call's return. -/
def CallFrame (PR : ProgramRepr) (b : Ctx) (x : Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (st : MachineState) : Prop :=
  ∃ (r : Run) (g : Nat → BitVec 64) (s : MachineState), program = r.program ∧ bl = r.bl ∧ RunOk PR b x r ∧
    At2 b.k b.m0 frameSize b.Out NoH callProve (fun _ _ ↦ True) g s (rtRel b.σ₀.own) ∧ GW r 0 0 g ∧ x.rho < 2 ^ 32 ∧ ¬ (b.cap ≠ 0 ∧ b.buf.toNat = 0) ∧ g 22 = b.outp ∧
    Match (callProve.envAt b.k g s.data) wCallProve.S0 st.data ∧ Stop.Ok (callProve.envAt b.k g s.data) b.k st (.call cpuProveLabel afterProve.i) ∧
    RtNow b σ st.data.dmem ∧ TodoOk b σ (r.elems 0 ++ r.wb ++ r.bl) r.dh st.data.dmem

/-- **The output's buffer is the same** in `m'` as in `m`. -/
def _root_.ProverX64V3Clmul.Shim.Ctx.SameBuf (b : Ctx) (m m' : MachineData) : Prop := ∀ q, InRange b.buf b.cap q → m'.dmem.get? q = m.dmem.get? q

/-- **At the call of `cpu::prove`**, with `H` held: the arguments that passed (`ArgsOk`); `CpuProveHeldPre`, for a program that `start` made from the input;
`Q` of the live blocks; where the arguments are; that the program is apart from the other objects; which bytes are as at the entry; and Prove's own
frame (`CallFrame`). No end of a theorem has this predicate: `ExecOnce.AtCpuProve`, `CallsCpuProve` and `AtCallerKept` do not ask for the frame. -/
def AtCpuProve (H : HoldSet) (Q : List HeapBlock → Prop) (PR : ProgramRepr) (b : Ctx) (x : Input) (st : MachineState) :
    Prop :=
  st.pc = Kraken.label! cpuProveLabel ∧ ArgsOk b x ∧ ∃ σ program bl, StartProgram x program ∧
    CpuProveHeldPre H PR b.rt b.S σ x program bl x.rho st.data ∧ Q σ.live ∧ AtSlots b st.data ∧
    ProgramApart bl st.data ∧ CodeSame b st.data.dmem ∧ CallFrame PR b x σ program bl st

/-- `QStarted` with what `H` says of the live blocks and of the hole, at `start`'s call and at its return. -/
def QStartedLive (PR : ProgramRepr) (b : Ctx) (H : HoldSet) (Q : List HeapBlock → Prop) (x : Input)
    (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  d.df = false ∧ g 66 = 0#64 ∧ g 67 = 0#64 ∧ ∃ σ m1 σ', (∀ a, σ.own a → b.Fresh a) ∧
    KeptRel (rtRel b.σ₀.own) b.m0.dmem m1.dmem ∧ RtNow b σ' d.dmem ∧ StartPost PR x b.outp b.res σ m1 σ' d.dmem ∧
    (H.LiveOk σ' ∧ Q σ'.live) ∧ ∀ q, H.F q → InHole q → (d.dmem.get? q).isNone

theorem QStartedLive.hole {g : Nat → BitVec 64} {d : MachineData} (h : QStartedLive PR b H Q x g d) :
    ∀ q, H.F q → InHole q → (d.dmem.get? q).isNone := by
  obtain ⟨-, -, -, σ, m1, σ', -, -, -, -, -, h⟩ := h
  exact h

/-- `start`'s return at the watched runtime. -/
theorem QStartedLive.watch (K : HoldEntry b H R) {g : Nat → BitVec 64} {d : MachineData}
    (h : QStartedLive PR b H Q x g d) : QStarted PR (b.watch H Q) x g d := by
  obtain ⟨h1, h2, h3, σ, m1, σ', h4, h5, h6, h7, h10, h11⟩ := h
  refine ⟨h1, h2, h3, σ.hold H.holes, m1, σ'.hold H.holes, fun a ha ↦ ha.elim
    (fun ha ↦ (h4 a ha).imp_left .inl) fun ha ↦ .inl (.inr ha),
    KeptOff.rel fun p hp hm ↦ h5.off p (fun hx ↦ hp (.inl hx)) hm, rtNow_watch K h6 h10 h11, ?_⟩
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, h7⟩ := h7
  refine ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ?_⟩
  rcases hs : ProverAsm.Model.Shim.start (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
    (ProverAsm.Model.Shim.Contents.ofAreas A) o with s | ⟨p, o'⟩
  · simp only [hs] at h7 ⊢
    exact h7
  · simp only [hs] at h7 ⊢
    obtain ⟨e1, p', bl, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := h7
    refine ⟨e1, p', bl, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, fun l hl ↦ ?_⟩
    obtain ⟨u1, u2, u3⟩ := e12 l hl
    exact ⟨u1, by rwa [holes_live], fun i hi ↦ (u3 i hi).imp_left .inl⟩

/-! ## The entry's steps -/

/-- **A stretch of the entry's own code that writes only its frame and the output's struct leaves the output's buffer alone.** -/
theorem leaf_buf (he : EntryBase c x R) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH A P g st (rtRel c.σ₀.own)) {lim : List (Nat × Nat × Nat)} (hlim : limOk A lim = true)
    (hs : SameOutside st.data.dmem st1.data.dmem (InLim (A.envAt c.k g st.data) lim)) : c.SameBuf st.data st1.data := fun q hq ↦
  hs q fun h ↦ (lim_cases he hrs hA.fixed hlim h).elim (buf_apart he hq).1 (buf_apart he hq).2

/-- What the cut before `cpu::prove` has written is on the entry's stack or in the output. -/
theorem dirty_in (he : EntryBase c x R) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    {g : Nat → BitVec 64} (hfx : Fixed c.m0 frameSize g) {d : MachineData} {q : BitVec 64}
    (h1 : ¬ InRange (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) q) (h2 : ¬ InRange c.outp 32 q) :
    ¬ InLim (A.envAt c.k g d) dirty0 q := by
  have hs := h1
  have ho := h2
  clear h1 h2
  rintro ⟨w, hw, a, n, hb, h1, h2⟩
  have hA0 : A.rs[0]? = some (17, frameSize + 8) := by
    rw [← List.getElem?_take_of_lt (show 0 < 6 by omega), hrs]; rfl
  have hA2 : A.rs[2]? = some (Reg64.rsi.idx, 32) := by
    rw [← List.getElem?_take_of_lt (show 2 < 6 by omega), hrs]; rfl
  have hfs : frameSize = 912 := rfl
  have h3 := he.rsp
  have h4 := stack_toNat he
  have h5 := Ctx.base_toNat he
  simp only [dirty0, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · rw [show (A.envAt c.k g d).regions[0]? = _ from base0 hA0 hfx d _, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    refine hs ?_
    rw [inRange_iff (by omega)]
    omega
  · rw [show (A.envAt c.k g d).regions[2]? = _ from base2 hA2 hfx d _, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    have h6 := he.noWrap (c.outp, 32) (by simp [Ctx.objs])
    refine ho ?_
    dsimp only at h6
    rw [inRange_iff h6]
    omega

/-- The frame that the cut before `cpu::prove` has written is off the held bytes. -/
theorem dirty_off (K : HoldEntry c H R) (he : EntryBase c x R) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    {g : Nat → BitVec 64} (hfx : Fixed c.m0 frameSize g) {d : MachineData} {q : BitVec 64} (hq : H.F q) :
    ¬ InLim (A.envAt c.k g d) dirty0 q :=
  dirty_in he hrs hfx (K.objs.range (b := (c.base - BitVec.ofNat 64 c.S, c.S + frameSize + 8)) (by simp [Ctx.callObjs]) q hq)
    (K.objs.range (b := (c.outp, 32)) (by simp [Ctx.callObjs]) q hq)

/-- **The entry's code to the call of `cpu::prove`**, `d` the memory there, changes no byte but on its stack, in the output and its buffer. -/
theorem code_same (he : EntryBase c x R) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH callProve P g s (rtRel c.σ₀.own)) {d : DataMem}
    (hs : SameOutside s.data.dmem d (InLim (callProve.envAt c.k g s.data) [(0, 0, 8)])) : CodeSame c d := fun q h1 h2 h3 h4 h5 ↦ by
  have hd := dirty_in he (A := callProve) rfl hA.fixed (d := s.data) h3 h4
  rw [hs q fun hx ↦ hd ?_]
  · refine hA.frame q fun hx ↦ ?_
    rcases hx with hx | hx | (hx | hx | hx) | hx
    · exact hd hx
    · exact hx.elim
    · exact h2 hx
    · exact h3 (Nat.lt_of_lt_of_le hx (by omega))
    · exact h5 hx
    · exact isNone_not_some hx h1
  · obtain ⟨w, hw, a, n, k1, k2, k3⟩ := hx
    obtain rfl := List.mem_singleton.mp hw
    refine ⟨(0, 0, frameSize), by simp [dirty0], a, n, k1, k2, ?_⟩
    have hfs : frameSize = 912 := rfl
    dsimp only at k3 ⊢
    omega

/-- **`H` is held in the memory `d`**, with the runtime at `σ`, if its bytes are as at the entry there and `σ` shows none but its own blocks. -/
theorem held_of_same (K : HoldEntry c H R) {d : DataMem} {σ : RtState} (hs : ∀ q, H.F q → ¬ InHole q → d.get? q = c.m0.dmem.get? q) (hn : RtNow c σ d) (hX : H.LiveOk σ)
    (hh : ∀ q, H.F q → InHole q → (d.get? q).isNone) : Held H σ d := by
  have hown : ∀ q, H.F q → ¬ InHole q → ¬ c.Fresh q := fun q hq hq' ho ↦
    ho.elim (K.held.own q hq hq') fun ho ↦ isNone_not_some ho (K.held.isSome hq hq')
  refine ⟨fun q hq ↦ ?_, K.held.mapped, K.held.hole, fun q hq hq' ho ↦ hown q hq hq' (hn.2.2.2 q ho), hX.2.1,
    fun l hl ↦ ⟨hX.1 l hl, (K.held.hid l hl).2⟩, hn.2.1.2.1, hX.2.2⟩
  by_cases hq' : InHole q
  · rw [Option.isNone_iff_eq_none.mp (hh q hq hq'), Option.isNone_iff_eq_none.mp (K.held.hole q hq hq')]
  · rw [K.mem, hs q hq hq']

/-- A held byte is at a cut after `start` as at the entry. -/
theorem cut_same (K : HoldEntry c H R) (he : EntryBase c x R) {A : Cut2} (hrs : A.rs.take 6 = baseRs) (hdirty : A.dirty = dirty0) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 frameSize c.Out NoH A P g s (rtRel c.σ₀.own)) {q : BitVec 64} (hq : H.F q) (hq' : ¬ InHole q) :
    s.data.dmem.get? q = c.m0.dmem.get? q := by
  refine hA.frame q fun hx ↦ ?_
  rcases hx with hx | hx | (hx | hx | hx) | hx
  · rw [hdirty] at hx
    exact dirty_off K he hrs hA.fixed hq hx
  · exact hx.elim
  · exact K.held.own q hq hq' hx
  · refine K.objs.range (b := (c.base - BitVec.ofNat 64 c.S, c.S + frameSize + 8)) (by simp [Ctx.callObjs]) q hq ?_
    exact Nat.lt_of_lt_of_le hx (by omega)
  · exact K.objs.range (b := (c.buf, c.cap)) (by simp [Ctx.callObjs]) q hq hx
  · exact isNone_not_some hx (K.held.isSome hq hq')

/-- **`H` is held at the call of `cpu::prove`**, `d` the memory there: from the cut, and from the watched runtime. -/
theorem held_call (K : HoldEntry c H R) (he : EntryBase c x R) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH callProve P g s (rtRel c.σ₀.own)) {d : DataMem}
    (hs : SameOutside s.data.dmem d (InLim (callProve.envAt c.k g s.data) [(0, 0, 8)])) {σ : RtState}
    (hn : RtNow c σ d) (hX : H.LiveOk σ) (hh : ∀ q, H.F q → InHole q → (d.get? q).isNone) : Held H σ d := by
  refine held_of_same K (fun q hq hq' ↦ (hs q fun hx ↦ dirty_off K he (A := callProve) rfl hA.fixed (d := s.data) hq ?_).trans (cut_same K he rfl rfl hA hq hq')) hn hX hh
  obtain ⟨w, hw, a, n, h1, h2, h3⟩ := hx
  obtain rfl := List.mem_singleton.mp hw
  refine ⟨(0, 0, frameSize), by simp [dirty0], a, n, h1, h2, ?_⟩
  have hfs : frameSize = 912 := rfl
  dsimp only at h3 ⊢
  omega

/-- **From the cut at the call of `cpu::prove` to `cpu::prove`'s entry**, with `H` held there. -/
theorem prove_call (he : EntryBase c x R) (hr : RunOk PR c x r)
    (hpl : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k) (K : HoldEntry c H R) {g : Nat → BitVec 64}
    {s : MachineState} (hA : At2 c.k c.m0 frameSize c.Out NoH callProve (QCall c x r) g s (rtRel c.σ₀.own))
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hAw : At2 (c.watch H Q).k (c.watch H Q).m0 frameSize (c.watch H Q).Out NoH callProve P g s
    (rtRel (c.watch H Q).σ₀.own))
    (hrw : Rt (c.watch H Q) (r.elems 0 ++ r.wb ++ r.bl) r.dh s.data.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ AtCpuProve H Q PR c x st ∧ c.SameBuf s.data st.data) s := by
  have hp := hA.p
  refine At2.walk hpl hA wCallProve ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hA0 : callProve.rs[0]? = some (17, frameSize + 8) := rfl
  have hfs : frameSize = 912 := rfl
  obtain ⟨-, hk1, hsame⟩ := leaf_rt he rfl hA hm (lim := [(0, 0, 8)]) (by heavy_decide) (by rfl)
    hp.rt
  obtain ⟨σ, hn1, ht1, hF1, hQ⟩ : ∃ σ, RtNow c σ s1.data.dmem ∧ TodoOk c σ
    (r.elems 0 ++ r.wb ++ r.bl) r.dh s1.data.dmem ∧
      Held H σ s1.data.dmem ∧ Q σ.live := by
    obtain ⟨⟨σw, hnw, htw⟩, -, -⟩ := leaf_rt (K.hyp he) rfl hAw hm (lim := [(0, 0, 8)]) (by heavy_decide) (by rfl)
      hrw
    obtain ⟨σ, rfl, hn, hX, hh⟩ := rtNow_base K rfl hnw
    exact ⟨σ, hn, todo_base K rfl htw, held_call K he hA hsame hn hX.1 hh, hX.2⟩
  have hb0 : (callProve.envAt c.k g s.data).regions[0]? = some (c.base, frameSize + 8) :=
    base0 hA0 hA.fixed s.data _
  have hrsp1 : rspOf s1.data = c.base := by
    rw [show c.base = c.base + BitVec.ofNat 64 0 by simp]
    exact leaf_ptr0 hA0 hA.fixed hm (by heavy_decide)
  have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 48 :=
    leaf_ptr0 hA0 hA.fixed hm (by heavy_decide)
  have hrsi : reg s1.data .rsi = c.base + BitVec.ofNat 64 424 :=
    leaf_ptr0 hA0 hA.fixed hm (by heavy_decide)
  have hr8 : reg s1.data .r8 = c.base + BitVec.ofNat 64 376 :=
    leaf_ptr0 hA0 hA.fixed hm (by heavy_decide)
  have hrdx : reg s1.data .rdx = g 21 := hm.regs .rdx (.var 21) (by heavy_decide)
  have hrcx : reg s1.data .rcx = g 24 := hm.regs .rcx (.var 24) (by heavy_decide)
  have hr9 : reg s1.data .r9 = g 23 := hm.regs .r9 (.var 23) (by heavy_decide)
  have hdf1 : s1.data.df = false := hm.df.trans hp.df
  -- The frame past the return address is the cut's.
  have hkeep : ∀ i, 8 ≤ i → i < frameSize + 8 →
      s1.data.dmem.get? (c.base + BitVec.ofNat 64 i) = s.data.dmem.get? (c.base + BitVec.ofNat 64 i) :=
    fun i h1 h2 ↦ hsame _ fun ⟨q, hq, b, sz, hb, hlo, hhi⟩ ↦ by
      simp only [List.mem_singleton] at hq
      subst hq
      dsimp only at hb hlo hhi
      rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      have := he.rsp
      have hbt := Ctx.base_toNat he
      rw [toNat_add_ofNat _ _ (by omega)] at hhi
      omega
  have hlive : ∀ b ∈ r.bl, b ∈ σ.live := fun b hb ↦ (ht1.2 b (by simp [hb])).1
  have hwlt : r.wlen < 2 ^ 63 := by have := hr.wcap; omega
  have hfresh : ∀ b ∈ r.elems 0 ++ r.wb ++ r.bl, ∀ i < b.2,
      ¬ scratchRet s1.data c.S (b.1 + BitVec.ofNat 64 i) := fun b hb i hi h ↦ by
    -- The run's blocks are fresh, the call's stack is not.
    have hf := (ht1.2 b hb).2.1 i hi
    have := he.rsp
    have hs := stack_toNat he
    unfold scratchRet at h
    rw [hrsp1] at h
    obtain ⟨j, hj, hj'⟩ := inRange_exists (by unfold NoWrap; omega) h
    rw [hj'] at hf
    obtain ⟨h1, h2⟩ := stack_byte he (j := j) (by omega)
    exact Ctx.not_fresh h1 h2 hf
  have hwitn : WitnessIn PR s1.data.dmem (reg s1.data .rdx).toNat r.program.decoded.witness (r.elems 0 ++ r.wb) :=
    fun d' hd' ↦ by
      rw [hrdx, hp.gw.wptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr.wptrLt]
      exact witness_frame hr fun b hb i hi ↦
        (hd' b hb i hi).trans ((ht1.2 b (List.mem_append_left _ hb)).2.2.1 i hi)
  have hpre : CpuProvePreGot PR c.rt c.S σ x r.program r.bl x.rho s1.data := by
    refine ⟨rtpre_of he hn1 hk1 hrsp1, by call_rule hdf1, ?_, hlive,
      fun b hb ↦ hfresh b (by simp [hb]), ?_,
      ⟨r.elems 0 ++ r.wb, hwitn, fun b hb ↦
        ⟨(ht1.2 b (List.mem_append_left _ hb)).1, hfresh b (List.mem_append_left _ hb)⟩⟩, ?_,
      fun j hj ↦ ?_, ?_, ?_, ?_, by rw [hrsp1]; exact align_frame he.align rfl⟩
    · rw [hrsi]
      refine hr.programAt (fun i hi ↦ ?_) fun b hb i hi ↦ (ht1.2 b (by simp [hb])).2.2.1 i hi
      rw [addr_add, hkeep _ (by omega) (by rw [hr.pbytes] at hi; omega), ← addr_add]
      exact prog_at' hA0 hA hr hp.gw (fun w hw ↦ by simp [callProve, mk, hw]) i hi
    · rw [hrdx, hp.gw.wptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr.wptrLt]
      exact witness_frame hr fun b hb i hi ↦ (ht1.2 b (List.mem_append_left _ hb)).2.2.1 i hi
    · rw [hrcx, hp.gw.wlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hr.wlen]
    · rw [hr8, ← hp.pub j hj, ← frame_field hA0 hA (off := 376) (g0 := 60) (n := 6)
        (fun w hw ↦ by simp [callProve, mk, hw]) hj]
      exact ProverX64V3Clmul.Shim.wordOf_congr fun i hi ↦ by
        rw [addr_add, addr_add, hkeep _ (by omega) (by omega)]
    · rw [hr9, hp.g23, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hp.rate; omega)]
    · rw [hrdi, hrsi, hr8]
      refine callerObjs_frame he hn1 hk1 hrsp1 fun q hq ↦ ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨48, 296, rfl, by decide, by decide, by decide⟩
      · exact ⟨424, 216, rfl, by decide, by decide, by decide⟩
      · exact ⟨376, 48, rfl, by decide, by decide, by decide⟩
    · -- The slot and the program are the frame's, apart from the GOT slots.
      have hfg : ∀ {o n : Nat}, o + n ≤ frameSize → GotApart (c.base + BitVec.ofNat 64 o) n := by
        intro o n hon l hl i hi hin
        have := he.rsp
        have hbt := Ctx.base_toNat he
        have hs := stack_toNat he
        have hfs : frameSize = 912 := rfl
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hin
        apply he.gotApart _ objs_stack l hl i hi
        dsimp only
        rw [inRange_iff (by omega), hs]
        omega
      rw [hrdi, hrsi]
      exact ⟨hfg (by decide), hfg (by decide)⟩
  -- The held bytes and blocks at the call.
  have hstk : ∀ q, scratchRet s1.data c.S q → InRange (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) q := by
    intro q h
    have := he.rsp
    have hs := stack_toNat he
    unfold scratchRet at h
    rw [hrsp1] at h
    rw [inRange_iff (by omega)] at h ⊢
    omega
  have hstkM : (c.base - BitVec.ofNat 64 c.S, c.S + frameSize + 8) ∈ c.callObjs := by simp [Ctx.callObjs]
  have hat : HeldAt H c.S σ s1.data :=
    { toHeld := hF1, stack := fun q hq hx ↦ K.objs.range hstkM q hq (hstk q hx), got := K.got }
  have hoff : OffObjs H.F [(reg s1.data .rdi, 296), (reg s1.data .rsi, 216), (reg s1.data .r8, 48)] := by
    rw [hrdi, hrsi, hr8]
    intro w hw i hi hq
    have : ∃ o n, w = (c.base + BitVec.ofNat 64 o, n) ∧ 0 < n ∧ o + n ≤ frameSize + 8 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨48, 296, rfl, by decide, by decide⟩
      · exact ⟨424, 216, rfl, by decide, by decide⟩
      · exact ⟨376, 48, rfl, by decide, by decide⟩
    obtain ⟨o, n, rfl, h0, hn⟩ := this
    exact K.objs.range hstkM _ hq (stack_of_frame he hn (inRange_offset hi))
  have hvis : ∀ b ∈ r.elems 0 ++ r.wb ++ r.bl, b ∉ H.L := fun b hb hL ↦ by
    obtain ⟨-, h1, h2⟩ := K.held.hid b hL
    obtain ⟨h3, h4⟩ := h2 0 h1.2.2.2.1
    rcases (ht1.2 b hb).2.1 0 h1.2.2.2.1 with hx | hx
    · exact K.held.own _ h3 h4 hx
    · exact isNone_not_some hx (K.held.isSome h3 h4)
  exact .done _ ⟨⟨hpc.1, ⟨hp.rate, hp.buf⟩, σ, r.program, r.bl, ⟨r.A, r.pI, r.pH, r.pA, r.pNB, r.pNL, r.pS, r.pE, r.pV, r.o,
    hr.encodes, hr.mainFrame, hr.areas, hr.start⟩, ⟨hpre, hat, hoff, fun b hb ↦ hvis b (by simp [hb]), _, hwitn,
      fun b hb ↦ ⟨⟨(ht1.2 b (List.mem_append_left _ hb)).1, hvis b (List.mem_append_left _ hb)⟩,
        hfresh b (List.mem_append_left _ hb)⟩⟩, hQ, ⟨hpc.2, hrsp1, hrdi, hrsi, hr8⟩, programApart_call he hr hrdi hrsi hr8, code_same he hA hsame,
    r, g, s, rfl, rfl, hr, { hA with p := trivial }, hp.gw, hp.rate, hp.buf, hp.outp, hm, hpc, hn1, ht1⟩, leaf_buf he rfl hA (lim := [(0, 0, 8)]) (by rfl) hsame⟩

/-- **At the call of `cpu::prove`**, from the watched entry. -/
theorem prove_watched (hc : c = b.watch H Q) (he0 : EntryBase b x R) (K : HoldEntry b H R)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hr : RunOk PR b x r) {g : Nat → BitVec 64}
    {s : MachineState} (hA : At2 c.k c.m0 frameSize c.Out NoH callProve (QCall c x r) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (fun st ↦ AtCpuProve H Q PR b x st ∧ b.SameBuf s.data st.data) s := by
  have hq := hA.p
  have hAb := at_base (P' := QCall b x r) hc hA rfl (rt_held K hc hq.rt)
    ⟨rt_base K hc hq.rt, hq.df, hq.gw, hq.rate, hq.g23, by subst hc; exact hq.buf,
      by subst hc; exact hq.outp,
      hq.pub⟩
  subst hc
  exact prove_call he0 hr hp K hAb hA hq.rt

/-- The second drop loop's entry at the watched runtime is one at the entry's own. -/
theorem bad_base (K : HoldEntry b H R) (hc : c = b.watch H Q) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lEntry L2 true) (PEntry C c x r true) g s (rtRel c.σ₀.own)) :
    At2 b.k b.m0 frameSize b.Out NoH (lEntry L2 true) (PEntry C b x r true) g s (rtRel b.σ₀.own) := by
  have hp := hA.p
  refine at_base hc hA rfl (rt_held K hc hp.rt) ?_
  have hrt := rt_base K hc hp.rt
  subst hc
  exact ⟨hrt, hp.df, hp.wptr, hp.wlen, hp.wcap, hp.prog, hp.len, hp.fpc, hp.lt, hp.status, hp.bytes⟩

/-- **From `start`'s success to the call of `cpu::prove`, with `H` held there**, or to the second drop loop with a bad input, for any end `E` that follows from there. -/
theorem startOk_ends {E : MachineState → Prop} (hc : c = b.watch H Q) (he0 : EntryBase b x R) (K : HoldEntry b H R)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hbad : ∀ {r g s}, RunOk PR b x r → At2 c.k c.m0 frameSize c.Out NoH (lEntry L2 true) (PEntry C c x r true) g s (rtRel c.σ₀.own) →
      Eventually (step1 Host.exe) E s) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH startOk (QStartOk PR c x) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (fun st ↦ (AtCpuProve H Q PR b x st ∧ b.SameBuf s.data st.data) ∨ E st) s := by
  obtain ⟨r, hr, hrt, hdf, hg66, hg67, hd, hso⟩ := hA.p
  have he : EntryBase c x R := by rw [hc]; exact K.hyp he0
  have hpl : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k := by rw [hc]; exact hp
  have hrb := runOk_base K hc hr hrt
  have hrate : (SBool.cmp .eq .W64 (.bin .shr .W64 (.load 1 184 8) (.lit 32)) (.lit 0)).eval
      (startOk.envAt c.k g s.data) = decide (x.rho < 2 ^ 32) := by
    rw [shr32_eval, rho_load he rfl rfl rfl rfl hA, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (rho_lt he)]
  have hcapc : (SBool.cmp .eq .W64 (.load 2 8 8) (.lit 0)).eval (startOk.envAt c.k g s.data) =
      decide (c.cap = 0) := by
    rw [eval_cmp0, out_cap he rfl rfl rfl hA]
    exact ProverX64V3Clmul.Shim.ofNat_beq (he_cap_lt he) (by decide)
  have hbufc : (SBool.cmp .eq .W64 (.load 2 0 8) (.lit 0)).eval (startOk.envAt c.k g s.data) =
      decide (c.buf.toNat = 0) := by
    rw [eval_cmp0, out_buf he rfl rfl rfl hA, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff,
      ← BitVec.toNat_inj]
    simp
  -- A bad input: the second drop loop, the status `1`.
  have toBad : ∀ {S : SState} {s1 : MachineState}, Match (startOk.envAt c.k g s.data) S s1.data →
      s1.pc = Host.addrOf (c.k + (lEntry L2 true).i) →
      edgeOk2 sigBad startOk (lEntry L2 true) 6 S [(0, 0, frameSize)] = true →
      (startOk.dirty ++ [(0, 0, frameSize)]).all (covered sigBad [] startOk (lEntry L2 true)) =
        true →
      r.W C c x = ⟨ProverAsm.Model.Shim.statusBadInput, 0, 0, none⟩ →
      Eventually (step1 Host.exe) (fun st ↦ (AtCpuProve H Q PR b x st ∧ b.SameBuf s.data st.data) ∨ E st) s1 := by
    intro S s1 hm hpc hok hcv hW
    obtain ⟨hgw, -, -, -⟩ := start_ghosts he hr hso (σ := sigBad)
      (fun _ _ h ↦ lookup_append_of h) rfl rfl hA hg66 hg67 hd
    exact (hbad hrb (to_entry he rfl hA hrt (fun _ _ _ _ ↦ rfl) hdf hm hpc hok rfl hcv (by rw [hW]; exact hgw)
      (by rw [hW]; rfl) fun bs h ↦ by rw [hW] at h; cases h)).mono fun _ ↦ .inr
  -- The call of `cpu::prove`.
  have toCall : ∀ {S : SState} {s1 : MachineState}, Match (startOk.envAt c.k g s.data) S s1.data →
      s1.pc = Host.addrOf (c.k + callProve.i) →
      edgeOk2 sigStart startOk callProve 6 S [(0, 0, frameSize)] = true →
      (startOk.dirty ++ [(0, 0, frameSize)]).all (covered sigStart [] startOk callProve) = true → writesWithin S [(0, 0, frameSize)] = true →
      x.rho < 2 ^ 32 → ¬ (c.cap ≠ 0 ∧ c.buf.toNat = 0) →
      Eventually (step1 Host.exe) (fun st ↦ (AtCpuProve H Q PR b x st ∧ b.SameBuf s.data st.data) ∨ E st) s1 := by
    intro S s1 hm hpc hok hcv hw hrho hbuf
    have hsb : b.SameBuf s.data s1.data := by
      have h := leaf_buf he rfl hA (lim := [(0, 0, frameSize)]) (by rfl) (leaf_rt he rfl hA hm hw (by rfl) hrt).2.2
      subst hc
      exact h
    obtain ⟨hgw, h22, h23, hpub⟩ := start_ghosts he hr hso (σ := sigStart) (fun _ _ h ↦ h) rfl rfl
      hA hg66 hg67 hd
    refine Eventually.mono (prove_watched hc he0 K hp hrb
      (next_edge he rfl hA hrt hdf hm hpc hok rfl hcv
      (fresh2_none (by decide)) (fun q hq ↦ ?_) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      fun hrt' hdf' _ ↦ ⟨hrt', hdf', hgw, hrho, h23, hbuf, h22, hpub⟩)) fun _ h ↦ .inl ⟨h.1, fun q hq ↦ (h.2 q hq).trans (hsb q hq)⟩
    simp only [callProve, mk, List.mem_singleton] at hq
    subst hq
    exact alias_outA rfl h22 ((gOf_notin _ (by decide)).trans (hA.fixed.regs .rsi))
  refine At2.walk hpl hA wStartOk ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun s1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun s1 ⟨hm, hcd, hpc⟩ ↦ ?_,
      fun s1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- The rate past `2 ^ 32`.
    have h := hcd.1
    beta_reduce at h
    rw [eval_not, hrate] at h
    exact toBad hm hpc (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)
      (W_rate (by simpa using h))
  · -- No buffer.
    have h1 := hcd.1
    have h2 := hcd.2.1
    beta_reduce at h1 h2
    rw [hcapc] at h1
    rw [eval_not, hrate] at h2
    exact toCall hm hpc (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide) (by heavy_decide)
      (by simpa using h2) fun h ↦ h.1 (by simpa using h1)
  · -- A buffer of nonzero capacity at `0`.
    have h1 := hcd.1
    have h2 := hcd.2.1
    have h3 := hcd.2.2.1
    beta_reduce at h1 h2 h3
    rw [hbufc] at h1
    rw [hcapc] at h2
    rw [eval_not, hrate] at h3
    have hrho : x.rho < 2 ^ 32 := by simpa using h3
    exact toBad hm hpc (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)
      (W_buf hrho (by
            have h2' : ¬ c.cap = 0 := by simpa using h2
            have h1' : c.buf.toNat = 0 := by simpa using h1
            exact ⟨h2', h1'⟩))
  · -- The call.
    have h1 := hcd.1
    have h3 := hcd.2.2.1
    beta_reduce at h1 h3
    rw [hbufc] at h1
    rw [eval_not, hrate] at h3
    exact toCall hm hpc (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide) (by heavy_decide)
      (by simpa using h3) fun h ↦ (by simpa using h1 : ¬ c.buf.toNat = 0) h.2

/-- **From `start`'s return to the call of `cpu::prove`, with `H` held there**; or to the entry's return if `start` failed (`hfail`), or to the second drop loop with a bad input
(`hbad`), for any end `E` that follows from there. -/
theorem started_ends {E : MachineState → Prop} (hc : c = b.watch H Q) (he0 : EntryBase b x R) (K : HoldEntry b H R)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hbad : ∀ {r g s}, RunOk PR b x r → At2 c.k c.m0 frameSize c.Out NoH (lEntry L2 true) (PEntry C c x r true) g s (rtRel c.σ₀.own) →
      Eventually (step1 Host.exe) E s) (hfail : ∀ {s σ}, EntryReturn C b x s → RtNow c σ s.data.dmem → E s) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH started (QStarted PR c x) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (fun st ↦ ((AtCpuProve H Q PR b x st ∧ b.SameBuf s.data st.data) ∧ fieldOf s.data.dmem c.res 0 ≠ 2 ^ 64 - 1) ∨
      E st) s := by
  have he : EntryBase c x R := by rw [hc]; exact K.hyp he0
  have hpl : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k := by rw [hc]; exact hp
  obtain ⟨hdf, hg66, hg67, σ, m1, σ', hn1, hk1, hn2, A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, henc,
    hmf, hI, hH, hAr, hNB, hNL, hS, hE, hV, hm0⟩ := hA.p
  have hl : ∀ k, (Sym.load 0 (48 + 8 * k) 8).eval (started.envAt c.k g s.data) =
      BitVec.ofNat 64 (fieldOf s.data.dmem c.res k) := slot_load rfl hA.fixed fun _ ↦ rfl
  have hw0 : (SBool.cmp .eq .W64 (.load 0 48 8) (.lit 18446744073709551615)).eval
      (started.envAt c.k g s.data) = decide (fieldOf s.data.dmem c.res 0 = 2 ^ 64 - 1) := by
    rw [eval_cmp, show Sym.load 0 48 8 = Sym.load 0 (48 + 8 * 0) 8 from rfl, hl, eval_lit]
    exact ProverX64V3Clmul.Shim.ofNat_beq (LibcWitness.wordOf_lt _ _) (by decide)
  refine At2.walk hpl hA wStarted ⟨trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun s1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- `start` failed: the return with its status.
    have h := hcd.1
    beta_reduce at h
    rw [hw0] at h
    have h0 : fieldOf s.data.dmem c.res 0 = 2 ^ 64 - 1 := by simpa using h
    rcases hs : ProverAsm.Model.Shim.start
      (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
      (ProverAsm.Model.Shim.Contents.ofAreas A) o with st | ⟨program, o'⟩
    · simp only [hs] at hm0
      have hb : (started.envAt c.k g s.data).base 0 = c.base :=
        Env.base_eq (base0 rfl hA.fixed s.data _)
      have h4 : (Sym.load 0 56 4).eval (started.envAt c.k g s.data) =
          BitVec.ofNat 64 (fieldOf s.data.dmem c.res 1 % 2 ^ 32) := by
        show (started.envAt c.k g s.data).load 0 56 4 = _
        rw [load4, hb]
        show BitVec.ofNat 64 (wordOf s.data.dmem _ 4) = _
        rw [wordOf_four]
        unfold fieldOf Ctx.res
        rw [addr_add]
      have hAb := at_base (P' := fun _ _ ↦ True) hc hA rfl (rt_held K hc (todo := []) (dh := s.data.dmem)
        ⟨σ', hn2, List.nodup_nil, fun _ h ↦ by cases h⟩) trivial
      have hm0' := hm
      rw [show c.k = b.k by rw [hc]; rfl] at hm hpc h4
      have hn := (leaf_rt he rfl hA hm0' (lim := []) (by heavy_decide) rfl (todo := []) (dh := s.data.dmem) ⟨σ', hn2, List.nodup_nil, fun _ h ↦ by cases h⟩).1
      obtain ⟨σe, hne, -⟩ := hn
      refine .done _ (.inr (hfail (exit_with he0 hAb rfl rfl rfl (by decide) hm hdf hpc (by heavy_decide)
        (L := 0) (F := 0) hg66 hg67 (by decide) fun hout _ ↦ entryPost_err henc hmf
          ⟨hI, hH, hAr, hNB, hNL, hS, hE, hV⟩ hs ?_ hout) hne))
      show (s1.data.regs.get64 .rax).toNat % 2 ^ 32 = st
      rw [hm.regs .rax (.load 0 56 4) (by heavy_decide), h4]
      show (BitVec.ofNat 64 (fieldOf s.data.dmem c.res 1 % 2 ^ 32)).toNat % 2 ^ 32 = st
      rw [BitVec.toNat_ofNat]
      have := hm0.2
      omega
    · simp only [hs] at hm0
      exact absurd h0 hm0.1
  · -- `start` succeeded: the run.
    have h := hcd.1
    beta_reduce at h
    rw [hw0] at h
    have h0 : fieldOf s.data.dmem c.res 0 ≠ 2 ^ 64 - 1 := by simpa using h
    rcases hs : ProverAsm.Model.Shim.start
      (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
      (ProverAsm.Model.Shim.Contents.ofAreas A) o with st | ⟨program, o'⟩
    · simp only [hs] at hm0
      exact absurd hm0.1 h0
    simp only [hs] at hm0
    obtain ⟨-, p', bl, hperm, ⟨⟨bs, hbl, hbs, hprog⟩, hpok, hpbl⟩, hslice, hwlen, hle, hcap, hshape, h30, hpub,
      hown⟩ := hm0
    obtain ⟨r, hr, hrt, hdh, hso⟩ := run_of hn1 hk1 hn2 henc hmf
      ⟨hI, hH, hAr, hNB, hNL, hS, hE, hV⟩ hs hperm hbl hbs hprog hpok hpbl hslice hwlen hle hcap hshape h30
      hpub hown
    obtain ⟨-, -, hsame⟩ := leaf_rt he rfl hA hm (lim := []) (by heavy_decide) rfl hrt
    have hd : ∀ p, s1.data.dmem.get? p = r.dh.get? p := fun p ↦
      (hsame p not_inLim_nil).trans (by rw [hdh])
    have hb2 : (startOk.envAt c.k g s1.data).base 2 = c.outp :=
      Env.base_eq (base2 rfl hA.fixed s1.data _)
    have hstep := next_edge he rfl hA hrt hdf hm hpc (B := startOk) (P' := QStartOk PR c x)
      (σ := []) (p := 6) (lim := []) (by heavy_decide) rfl (by heavy_decide)
      (fresh2_none (by decide)) (fun q hq ↦ by
        simp only [startOk, mk, List.mem_singleton] at hq
        subst hq
        rw [gOf_nil]
        show (Sym.load 0 (48 + 8 * 30) 8).eval _ = _ + BitVec.ofInt 64 (0 : Int)
        rw [slot_load rfl hA.fixed hd 30, hso.outp, hb2]
        simp)
      (by rw [gOf_nil]; exact align344 he rfl hA.fixed)
      fun hrt' hdf' _ ↦ ⟨r, hr, hrt', hdf', hg66, hg67, hd, hso⟩
    rw [gOf_nil] at hstep
    exact (startOk_ends hc he0 K hp hbad hstep).mono fun _ h ↦ h.imp_left fun h ↦ ⟨⟨h.1, fun q hq ↦ (h.2 q hq).trans (hsame q not_inLim_nil)⟩, h0⟩

/-- **`started_final` with `H` held** at the call of `cpu::prove`, which is not reached if `start` failed. The other end is the return: nothing allocates after `start`. -/
theorem started_held (hc : c = b.watch H Q) (G : HeldStarted PR b H x R) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH started (QStarted PR c x) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (fun st ↦ (AtCpuProve H Q PR b x st ∧ fieldOf s.data.dmem c.res 0 ≠ 2 ^ 64 - 1) ∨
      EntryReturn C b x st) s :=
  (started_ends hc G.he G.off G.hp (fun hr hB ↦ (entry2_ended G.he hr G.hp G.hfree G.hdrop (bad_base G.off hc hB)).mono fun _ h ↦ h.1) (fun h _ ↦ h) hA).mono fun _ ↦ Or.imp_left fun h ↦ ⟨h.1.1, h.2⟩

end

end

#guard_axioms started_held

end ProverAsm.Contract.Prove
