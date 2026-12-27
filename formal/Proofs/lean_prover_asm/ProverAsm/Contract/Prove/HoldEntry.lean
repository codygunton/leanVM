module

public import ProverAsm.Contract.Prove.HoldProve
public import ProverX64V3Clmul.Shim.Main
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

`entry_held_spec`: the entry's machine proof (`entry_spec`) for an entry with a set `H` of held bytes and blocks
(`HoldEntry`), so that `cpu::prove` is called with them held (`CpuProveHeld`). The conclusion is `entry_spec`'s own
`Final`.

**`start`** is a premise with three more clauses at its return (`StartSpecLive`): each live block stays live, the bytes
of a new one are the runtime's or were unmapped, and the hole stays unmapped. With them no contract of `start` at
another runtime is needed. `start` reads static data (`StartStatics`) that must not be the runtime's, so `H` cannot be
held through it with `Runtime.hold`.

**Why the four steps are done again.** The cuts of the entry's proof do not say which blocks are live. `Ctx.watch H` is
the same entry with a runtime whose invariant says it: no live block but those of `H.L` has a byte of `H.F`, those of
`H.L` are live, and the held bytes of the hole are unmapped. The steps from `start`'s return to the call of `cpu::prove`
(`started_held`, `startOk_held`: those of `Shim/Started.lean`) run there, and each exit goes back to the entry's runtime
(`at_base`). The first step (`entry_held`, `Shim/Main.lean`) and the call of `cpu::prove` (`prove_held`,
`Shim/Prove.lean`) are at the entry's runtime. The steps past it are those of `Shim/Copy.lean`.
-/

namespace ProverAsm.Contract.Prove

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverX64V3Clmul.Shim

@[expose] public section

/-! ## The entry whose runtime says which blocks are live -/

/-- The entry `b` with the runtime that says what is live and that the held bytes of the hole are unmapped. -/
def _root_.ProverX64V3Clmul.Shim.Ctx.watch (b : Ctx) (H : HoldSet) : Ctx :=
  { b with rt := (b.rt.hold H.holes).watch H.LiveOk, σ₀ := b.σ₀.hold H.holes }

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
variable [Host] {b c : Ctx} {H : HoldSet} {R : BitVec 64 → Prop} {x : Input}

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
theorem HoldEntry.hyp (K : HoldEntry b H R) (he : EntryHyp b x R) : EntryHyp (b.watch H) x R := by
  have hF : HeldAt H.holes b.S b.σ₀ b.m0 :=
    { toHeld := holes_held K.held
      stack := fun q hq hs ↦ K.mapped_off (by
        obtain ⟨i, hi, rfl⟩ := range_offset hs
        exact he.rt.1.2.2 i hi) hq
      got := fun l hl i hi hq ↦ K.got l hl i hi hq.1 }
  have hr := he.rt.hold hF
  exact {
    input := he.input
    output := he.output
    stack := he.stack
    align := he.align
    rt := ⟨hr.1, ⟨hr.2.1, ⟨fun l hl ↦ (holes_live b.σ₀).symm ▸ (K.held.hid l hl).1,
      fun l hl ↦ K.held.vis l ((holes_live b.σ₀) ▸ hl), K.held.threads⟩⟩, hr.2.2⟩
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
    statics := by
      obtain ⟨h1, gb, h2, h3, h4⟩ := he.statics
      have hc : ∀ d, StaticsContent b.σ₀ d → StaticsContent (b.watch H).σ₀ d := fun d hd ↦
        ⟨⟨fun i hi ho ↦ ho.elim (hd.1.1 i hi) (K.mapped_off (K.statics _ tables_static i hi)), by
          have := hd.1.2
          rwa [show (b.watch H).σ₀.live = b.σ₀.live from holes_live b.σ₀]⟩, hd.2⟩
      exact ⟨hc _ h1, gb, fun d' hd ↦ hc _ (h2 d' hd), h3,
        fun r hr i hi hx ↦ hx.elim (h4 r hr i hi) (K.mapped_off (K.statics r hr i hi))⟩
    areas := fun p hp ↦
      have ⟨h1, h2, h3, h4⟩ := he.areas p hp
      ⟨h1, h2, h3, fun hx ↦ hx.elim h4 fun hx ↦ K.areas p hp hx.1 hx.2⟩ }

/-! ## Between the two runtimes -/

theorem rtNow_base (K : HoldEntry b H R) (hc : c = b.watch H) {σ : RtState} {d : DataMem} (h : RtNow c σ d) :
    ∃ r : RtState, σ = r.hold H.holes ∧ RtNow b r d ∧ H.LiveOk r ∧ ∀ q, H.F q → InHole q → (d.get? q).isNone := by
  subst hc
  obtain ⟨⟨⟨r, rfl, h1, hH⟩, hX⟩, h2, h5, h8⟩ := h
  refine ⟨r, rfl, ⟨h1, liveApart_unhold h2 hH, (gotSlots_unhold h5 hH).1, fun a ho ↦ ?_⟩, ?_,
    fun q hq hh ↦ hH.isNone ⟨hq, hh⟩ hh⟩
  · rcases h8 a (.inl ho) with (hx | hx) | hx
    · exact .inl hx
    · exact .inr (K.held.isNone hx.1 hx.2)
    · exact .inr hx
  · exact ⟨fun l hl ↦ holes_live r ▸ hX.1 l hl, fun l hl ↦ hX.2.1 l ((holes_live r).symm ▸ hl), hX.2.2⟩

theorem rtNow_watch (K : HoldEntry b H R) {σ : RtState} {d : DataMem} (h : RtNow b σ d) (hX : H.LiveOk σ)
    (hh : ∀ q, H.F q → InHole q → (d.get? q).isNone) : RtNow (b.watch H) (σ.hold H.holes) d := by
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
    threads := hX.2.2 }
  exact ⟨⟨⟨σ, rfl, h.1, hH⟩,
    fun l hl ↦ (holes_live σ).symm ▸ hX.1 l hl, fun l hl ↦ hX.2.1 l (holes_live σ ▸ hl), hX.2.2⟩,
    liveApart_hold h.2.1 hH,
    gotSlots_hold h.2.2.1 fun l hl i hi hq ↦ K.got l hl i hi hq.1,
    fun a ho ↦ ho.elim (fun ho ↦ (h.2.2.2 a ho).imp_left .inl) fun ho ↦ .inl (.inr ho)⟩

variable {todo : List HeapBlock} {dh d : DataMem}

theorem todo_base (K : HoldEntry b H R) (hc : c = b.watch H) {r : RtState} (h : TodoOk c (r.hold H.holes) todo dh d) :
    TodoOk b r todo dh d := by
  subst hc
  refine ⟨h.1, fun l hl ↦ ⟨by simpa using (h.2 l hl).1, fun i hi ↦ ?_, (h.2 l hl).2.2⟩⟩
  rcases (h.2 l hl).2.1 i hi with (hx | hx) | hx
  · exact .inl hx
  · exact .inr (K.held.isNone hx.1 hx.2)
  · exact .inr hx

theorem rt_base (K : HoldEntry b H R) (hc : c = b.watch H) (h : Rt c todo dh d) : Rt b todo dh d := by
  obtain ⟨σ, hn, ht⟩ := h
  obtain ⟨r, rfl, hr, -⟩ := rtNow_base K hc hn
  exact ⟨r, hr, todo_base K hc ht⟩

/-- The held bytes of the hole are as at the entry. -/
theorem rt_held (K : HoldEntry b H R) (hc : c = b.watch H) (h : Rt c todo dh d) :
    ∀ q, H.F q → InHole q → d.get? q = b.m0.dmem.get? q := fun q hq hh ↦ by
  obtain ⟨σ, hn, -⟩ := h
  obtain ⟨-, -, -, -, hN⟩ := rtNow_base K hc hn
  rw [Option.isNone_iff_eq_none.mp (hN q hq hh), Option.isNone_iff_eq_none.mp (K.held.isNone hq hh)]

variable {PR : ProgramRepr} {r : Run}

theorem runOk_base (K : HoldEntry b H R) (hc : c = b.watch H) (hr : RunOk PR c x r)
    (h : Rt c (r.elems 0 ++ r.wb ++ r.bl) dh d) : RunOk PR b x r := by
  have hf : ∀ l ∈ r.bl ++ wBlocks r.dh r.wptr r.wlen r.wcap, FreshB b l := fun l hl ↦ by
    obtain ⟨σ, -, -, h2⟩ := rt_base K hc h
    rw [wBlocks_eq] at hl
    exact (h2 l (List.mem_append.mpr (List.mem_append.mp hl).symm)).2.1
  subst hc
  exact ⟨hr.encodes, hr.mainFrame, hr.areas, hr.start, hr.pbytes, hr.prog, hr.pslot, hr.pok, hr.pbl, hr.witness,
    hr.wlen, hr.wcap, hr.wptrLt, hr.shape, hf, hr.nodup⟩

theorem slot_base (hc : c = b.watch H) (h : SlotOk c x r) : SlotOk b x r := by
  subst hc
  exact ⟨h.prog, h.wcap, h.wptr, h.wlen, h.outp, h.pub⟩

/-- **A cut of the watched entry is one of the entry**, if the held bytes of the hole are as at the entry. -/
theorem at_base (hc : c = b.watch H) {A : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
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
    At2 (b.watch H).k (b.watch H).m0 frameSize (b.watch H).Out NoH A P' g s (rtRel (b.watch H).σ₀.own) := by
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
  {H : HoldSet} {R : BitVec 64 → Prop} {r : Run}

/-- `start`'s postcondition with what it leaves live: `StartPostM`, and each live block is still live, the bytes of a
new one are the runtime's or were unmapped at the call, and the hole is left alone. -/
def StartPostLive (PR : ProgramRepr) (rt : Runtime) (S : Nat) (σ : RtState) (x : Input) (m m' : MachineData) : Prop :=
  let res := reg m .rdi; let outp := reg m .rdx
  ∃ σ', (RtPostW rt S σ σ' (fun p ↦ InRange res 296 p ∨ InRange (at' outp 16) 16 p ∨ (fun _ ↦ False) p) m m' ∧
      m'.df = false ∧ OutputWritten m'.dmem outp 0 0 ∧ StartPost PR x outp res σ m σ' m'.dmem) ∧ KeepsLive σ σ' ∧
    (∀ l ∈ σ'.live, l ∈ σ.live ∨ ∀ i < l.2, σ.own (l.1 + BitVec.ofNat 64 i) ∨
      (m.dmem.get? (l.1 + BitVec.ofNat 64 i)).isNone) ∧ HoleKept m m'

/-- **`start`'s contract with what it leaves live.** -/
def StartSpecLive (PR : ProgramRepr) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ x R buf cap, SpecOrAlloc (Kraken.label! startLabel) (StartPre rt S (fun _ ↦ False) σ x R buf cap)
    (StartPostLive PR rt S σ x)

/-- **The hypotheses of the entry that holds `H`**: `Hyps`, with `start`'s contract as `StartSpecLive` and
`cpu::prove`'s as `CpuProveHeld`, and `H`'s place at the entry. -/
structure HeldHyps (PR : ProgramRepr) (C : Callees (EntryTypes Trace Block)) (b : Ctx) (H : HoldSet) (x : Input)
    (R : BitVec 64 → Prop) : Prop where
  he : EntryHyp b x R
  off : HoldEntry b H R
  hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k
  hstart : StartSpecLive PR b.rt b.S
  hcpu : CpuProveHeld H PR C b.rt b.S x
  hfree : FreeSpec b.rt b.S
  hdrop : ProgramDropSpec PR b.rt b.S
  hmemcpy : MemcpySpec b.S

/-- `QStarted` with what `H` says of the live blocks and of the hole, at `start`'s call and at its return. -/
def QStartedLive (PR : ProgramRepr) (b : Ctx) (H : HoldSet) (x : Input) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  d.df = false ∧ g 66 = 0#64 ∧ g 67 = 0#64 ∧ ∃ σ m1 σ', RtNow b σ m1.dmem ∧
    KeptRel (rtRel b.σ₀.own) b.m0.dmem m1.dmem ∧ RtNow b σ' d.dmem ∧ StartPost PR x b.outp b.res σ m1 σ' d.dmem ∧
    (H.LiveOk σ ∧ ∀ q, H.F q → InHole q → (m1.dmem.get? q).isNone) ∧
    H.LiveOk σ' ∧ ∀ q, H.F q → InHole q → (d.dmem.get? q).isNone

theorem QStartedLive.hole {g : Nat → BitVec 64} {d : MachineData} (h : QStartedLive PR b H x g d) :
    ∀ q, H.F q → InHole q → (d.dmem.get? q).isNone := by
  obtain ⟨-, -, -, σ, m1, σ', -, -, -, -, -, -, h⟩ := h
  exact h

/-- `start`'s return at the watched runtime. -/
theorem QStartedLive.watch (K : HoldEntry b H R) {g : Nat → BitVec 64} {d : MachineData}
    (h : QStartedLive PR b H x g d) : QStarted PR (b.watch H) x g d := by
  obtain ⟨h1, h2, h3, σ, m1, σ', h4, h5, h6, h7, ⟨h8, h9⟩, h10, h11⟩ := h
  refine ⟨h1, h2, h3, σ.hold H.holes, m1, σ'.hold H.holes, rtNow_watch K h4 h8 h9,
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

/-- The frame that the cut before `cpu::prove` has written is off the held bytes. -/
theorem dirty_off (K : HoldEntry c H R) (he : EntryHyp c x R) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    {g : Nat → BitVec 64} (hfx : Fixed c.m0 frameSize g) {d : MachineData} {q : BitVec 64} (hq : H.F q) :
    ¬ InLim (A.envAt c.k g d) dirty0 q := by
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
    refine K.objs.range (b := (c.base - BitVec.ofNat 64 c.S, c.S + frameSize + 8)) (by simp [Ctx.callObjs]) q hq ?_
    dsimp only
    rw [inRange_iff (by omega)]
    omega
  · rw [show (A.envAt c.k g d).regions[2]? = _ from base2 hA2 hfx d _, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    have h6 := he.noWrap (c.outp, 32) (by simp [Ctx.objs])
    refine K.objs.range (b := (c.outp, 32)) (by simp [Ctx.callObjs]) q hq ?_
    dsimp only at h6 ⊢
    rw [inRange_iff h6]
    omega

/-- **`H` is held at the call of `cpu::prove`**, `d` the memory there: from the cut, and from the watched runtime. -/
theorem held_call (K : HoldEntry c H R) (he : EntryHyp c x R) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH callProve P g s (rtRel c.σ₀.own)) {d : DataMem}
    (hs : SameOutside s.data.dmem d (InLim (callProve.envAt c.k g s.data) [(0, 0, 8)])) {σ : RtState}
    (hn : RtNow c σ d) (hX : H.LiveOk σ) (hh : ∀ q, H.F q → InHole q → (d.get? q).isNone) : Held H σ d := by
  have hown : ∀ q, H.F q → ¬ InHole q → ¬ c.Fresh q := fun q hq hq' ho ↦
    ho.elim (K.held.own q hq hq') fun ho ↦ isNone_not_some ho (K.held.isSome hq hq')
  refine ⟨fun q hq ↦ ?_, K.held.mapped, K.held.hole, fun q hq hq' ho ↦ hown q hq hq' (hn.2.2.2 q ho), hX.2.1,
    fun l hl ↦ ⟨hX.1 l hl, (K.held.hid l hl).2⟩, hn.2.1.2.1, hX.2.2⟩
  by_cases hq' : InHole q
  · rw [Option.isNone_iff_eq_none.mp (hh q hq hq'), Option.isNone_iff_eq_none.mp (K.held.hole q hq hq')]
  · have hd := dirty_off K he (A := callProve) rfl hA.fixed (d := s.data) hq
    rw [K.mem, hs q fun hx ↦ hd ?_]
    · refine hA.frame q fun hx ↦ ?_
      rcases hx with hx | hx | (hx | hx | hx) | hx
      · exact hd hx
      · exact hx.elim
      · exact K.held.own q hq hq' hx
      · refine K.objs.range (b := (c.base - BitVec.ofNat 64 c.S, c.S + frameSize + 8)) (by simp [Ctx.callObjs]) q hq ?_
        exact Nat.lt_of_lt_of_le hx (by omega)
      · exact K.objs.range (b := (c.buf, c.cap)) (by simp [Ctx.callObjs]) q hq hx
      · exact isNone_not_some hx (K.held.isSome hq hq')
    · obtain ⟨w, hw, a, n, h1, h2, h3⟩ := hx
      obtain rfl := List.mem_singleton.mp hw
      refine ⟨(0, 0, frameSize), by simp [dirty0], a, n, h1, h2, ?_⟩
      have hfs : frameSize = 912 := rfl
      dsimp only at h3 ⊢
      omega

/-- **`prove_final` with `H` held** at the call of `cpu::prove`. -/
theorem prove_held (H' : Hyp PR c x R r) (K : HoldEntry c H R) (hcpu : CpuProveHeld H PR C c.rt c.S x)
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH callProve (QCall c x r) g s (rtRel c.σ₀.own))
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hAw : At2 (c.watch H).k (c.watch H).m0 frameSize (c.watch H).Out NoH callProve P g s (rtRel (c.watch H).σ₀.own))
    (hrw : Rt (c.watch H) (r.elems 0 ++ r.wb ++ r.bl) r.dh s.data.dmem) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  have he := H'.he
  have hr := H'.hr
  have hp := hA.p
  refine At2.walk H'.hp hA wCallProve ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hA0 : callProve.rs[0]? = some (17, frameSize + 8) := rfl
  have hfs : frameSize = 912 := rfl
  obtain ⟨-, hk1, hsame⟩ := leaf_rt he rfl hA hm (lim := [(0, 0, 8)]) (by heavy_decide) (by rfl)
    hp.rt
  obtain ⟨σ, hn1, ht1, hF1⟩ : ∃ σ, RtNow c σ s1.data.dmem ∧ TodoOk c σ (r.elems 0 ++ r.wb ++ r.bl) r.dh s1.data.dmem ∧
      Held H σ s1.data.dmem := by
    obtain ⟨⟨σw, hnw, htw⟩, -, -⟩ := leaf_rt (K.hyp he) rfl hAw hm (lim := [(0, 0, 8)]) (by heavy_decide) (by rfl)
      hrw
    obtain ⟨σ, rfl, hn, hX, hh⟩ := rtNow_base K rfl hnw
    exact ⟨σ, hn, todo_base K rfl htw, held_call K he hA hsame hn hX hh⟩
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
  have hpre : CpuProvePre PR c.rt c.S σ x r.program r.bl x.rho s1.data := by
    refine ⟨rtpre_of he hn1 hk1 hrsp1, hdf1, ?_, hlive,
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
    · -- The slot is the frame's, apart from the GOT slots.
      intro l hl i hi hin
      have := he.rsp
      have hbt := Ctx.base_toNat he
      have hs := stack_toNat he
      have hfs : frameSize = 912 := rfl
      rw [hrdi, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at hin
      apply he.gotApart _ objs_stack l hl i hi
      dsimp only
      rw [inRange_iff (by omega), hs]
      omega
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
  -- The ghosts past the call: the result's words (`70` on), the others the cut's.
  have hg' : ∀ d j, (j < 70 ∨ 83 ≤ j) → gC [] [] resM13 (callProve.envAt c.k g s.data) d j = g j :=
    fun d j hj ↦ by
      simp only [gC, List.find?_nil, resM13_none hj]
      rfl
  have hscr : ∀ a, scratch s1.data c.S a → c.Below a := fun a h ↦ by
    unfold scratch at h
    rwa [hrsp1] at h
  refine Eventually.bind (At2.callS (Stp := AtAllocFailure) (H' := NoH) hA hm hpc
    (Pc := CpuProveHeldPre H PR c.rt c.S σ x r.program r.bl x.rho)
    (Qc := CpuProvePostM C c.rt c.S σ x r.program x.rho)
    (fun m hm ↦ (hcpu σ r.program r.bl x.rho ⟨r.A, r.pI, r.pH, r.pA, r.pNB, r.pNL, r.pS, r.pE, r.pV, r.o,
      hr.encodes, hr.mainFrame, hr.areas, hr.start⟩ m hm).mono fun _ hs ↦ hs.imp_left fun ⟨a, b, σ', h, _⟩ ↦
        ⟨a, b, σ', h⟩) ⟨hpre, hat, hoff, fun b hb ↦ hvis b (by simp [hb]), _, hwitn,
      fun b hb ↦ ⟨⟨(ht1.2 b (List.mem_append_left _ hb)).1, hvis b (List.mem_append_left _ hb)⟩,
        hfresh b (List.mem_append_left _ hb)⟩⟩ rfl
    (σ := []) (res := []) (resM := resM13) (p := 6) (lim := [(0, 0, 8)]) (clim := [(0, 48, 344)])
    (cp := []) (Rc := Rc c σ (fun _ ↦ False) s1.data) (B := afterProve)
    (P' := fun g' d ↦ ∃ dp rb, PF C c x r dp rb rb 0 0 g' d) (by heavy_decide) ?_) fun s2 h ↦ ?_
  · intro s2 hq
    obtain ⟨σ', ⟨hrp, hown'⟩, hdf2, hkl, bl, hres, hO⟩ := hq
    rw [hrdi] at hrp hres
    -- The slot's bytes are the frame's.
    have hslot : ∀ a, InRange (c.base + BitVec.ofNat 64 48) 296 a → c.Held a :=
      fun a h ↦ frame_held he (by decide) h
    have hto : TodoOk c σ' (r.elems 0 ++ r.wb ++ r.bl) r.dh s2.data.dmem :=
      todo_post he hn1 ht1 (W := InRange (c.base + BitVec.ofNat 64 48) 296)
        (hrp.2.2.2.1.mono fun a h ↦ by
          rcases h with h | h | h | h
          · exact .inl h
          · exact .inr (.inl (hscr a h))
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr h)))
        (fun b hb ↦ hkl b (ht1.2 b hb).1 (ht1.2 b hb).2.2.2)
        fun b hb i hi h ↦ (hslot _ h).not_fresh ((ht1.2 b hb).2.1 i hi)
    have hn2 : RtNow c σ' s2.data.dmem := rtNow_post hrp hn1.2.2.2 hk1 fun a ha _ hns hsome ↦ by
      rcases hown' a ha with h | h
      · exact absurd h hns
      · rw [Option.isNone_iff_eq_none.mp h] at hsome
        cases hsome
    have hk2 : KeptRel (rtRel c.σ₀.own) c.m0.dmem s2.data.dmem := hk1.trans_rt hrp.keep (fun _ h ↦ h) hn1.2.2.2
    refine ⟨callEff_rt he rfl rfl hA hrp hn1.2.2.2 hk1 hrsp1 (G := fun _ ↦ False)
        (fun a h ↦ .inl ⟨(0, 48, 344), List.mem_singleton_self _, c.base, frameSize + 8, hb0, ?_⟩)
        (fun _ h ↦ h.elim) (fun r' b n h6 hr' ↦ absurd (regions_lt hr') (by
          show ¬ r' < 6
          omega)),
      fun _ hcd ↦ (List.not_mem_nil hcd).elim, fresh2_none (by decide), fun q hq ↦ ?_,
      fun _ hq ↦ (List.not_mem_nil hq).elim,
      fun a h ↦ .inl (covered_all (ex := exOf [] resM13) (gC_gok _ _ _ _ _) (by heavy_decide)
        (h.elim id False.elim)),
      s2.data.dmem, bl, ⟨σ', hn2, todo_owned hn1 hk1 ht1 hO fun b hb ↦ (hto.2 b hb).1⟩, hdf2,
      hp.gw.mono (fun j hj ↦ hg' _ j (by omega)) ((hg' _ 66 (by omega)).trans hp.gw.len)
        ((hg' _ 67 (by omega)).trans hp.gw.fpc) hp.gw.lt,
      fun b hb i hi ↦ (hto.2 b hb).2.2.1 i hi, hp.rate, hp.buf, (hg' _ 22 (by omega)).trans hp.outp,
      resultAt_congr (fun k hk ↦ ?_) hres⟩
    · have := he.rsp
      have hbt := Ctx.base_toNat he
      have hnw : (c.base + BitVec.ofNat 64 48).toNat = c.base.toNat + 48 :=
        toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by omega), hnw] at h
      dsimp only
      omega
    · simp only [afterProve, mk, List.mem_singleton] at hq
      subst hq
      exact alias_outA rfl ((hg' _ 22 (by omega)).trans hp.outp)
        ((hg' _ _ (by decide)).trans (hA.fixed.regs .rsi))
    · -- The result's word `k`: ghost `70 + k`, read after the call.
      have hmap : Mapped s2.data.dmem (c.base + BitVec.ofNat 64 48 + BitVec.ofNat 64 (8 * k)) 8 :=
        fun i hi ↦ by
          rw [addr_add, addr_add]
          exact hk2.getRt (held_frame he (by omega)).2.1 (held_frame he (by omega)).1
      simp only [resF, gC, List.find?_nil, resM13_find hk, Env.base_eq hb0]
      rw [show c.base + BitVec.ofNat 64 (48 + 8 * k) = c.base + BitVec.ofNat 64 48 +
        BitVec.ofNat 64 (8 * k) from (addr_add _ _ _).symm, word_eq hmap, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (LibcWitness.wordOf_lt _ _)]
      rfl
  · rcases h with h | h
    · obtain ⟨dp, rb, hp2⟩ := h.p
      exact post_final H' { h with p := hp2 }
    · exact .done _ (.inr h)

/-- **At the call of `cpu::prove`**, from the watched entry. -/
theorem prove_watched (hc : c = b.watch H) (G : HeldHyps PR C b H x R) (hr : RunOk PR b x r) {g : Nat → BitVec 64}
    {s : MachineState} (hA : At2 c.k c.m0 frameSize c.Out NoH callProve (QCall c x r) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C b x) s := by
  have hq := hA.p
  have hAb := at_base (P' := QCall b x r) hc hA rfl (rt_held G.off hc hq.rt)
    ⟨rt_base G.off hc hq.rt, hq.df, hq.gw, hq.rate, hq.g23, by subst hc; exact hq.buf,
      by subst hc; exact hq.outp,
      hq.pub⟩
  subst hc
  exact prove_held ⟨G.he, hr, G.hp, G.hfree, G.hdrop, G.hmemcpy⟩ G.off G.hcpu hAb hA hq.rt

/-- **`startOk_final` with `H` held** at the call of `cpu::prove`. -/
theorem startOk_held (hc : c = b.watch H) (G : HeldHyps PR C b H x R) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH startOk (QStartOk PR c x) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C b x) s := by
  obtain ⟨r, hr, hrt, hdf, hg66, hg67, hd, hso⟩ := hA.p
  have he : EntryHyp c x R := by rw [hc]; exact G.off.hyp G.he
  have hpl : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k := by rw [hc]; exact G.hp
  have hrb := runOk_base G.off hc hr hrt
  have hAb := at_base (P' := QStartOk PR b x) hc hA rfl (rt_held G.off hc hrt)
    ⟨r, hrb, rt_base G.off hc hrt, hdf, hg66, hg67, hd, slot_base hc hso⟩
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
      r.W C b x = ⟨ProverAsm.Model.Shim.statusBadInput, 0, 0, none⟩ →
      Eventually (step1 Host.exe) (Final C b x) s1 := by
    intro S s1 hm hpc hok hcv hW
    rw [show c.k = b.k by rw [hc]; rfl] at hm hpc
    obtain ⟨hgw, -, -, -⟩ := start_ghosts G.he hrb (slot_base hc hso) (σ := sigBad)
      (fun _ _ h ↦ lookup_append_of h) rfl rfl hAb hg66 hg67 hd
    exact ProverX64V3Clmul.Shim.entry2 G.he hrb G.hp G.hfree G.hdrop
      (to_entry G.he rfl hAb (rt_base G.off hc hrt) (fun _ _ _ _ ↦ rfl) hdf hm hpc hok rfl hcv (by rw [hW]; exact hgw)
        (by rw [hW]; rfl) fun bs h ↦ by rw [hW] at h; cases h)
  -- The call of `cpu::prove`.
  have toCall : ∀ {S : SState} {s1 : MachineState}, Match (startOk.envAt c.k g s.data) S s1.data →
      s1.pc = Host.addrOf (c.k + callProve.i) →
      edgeOk2 sigStart startOk callProve 6 S [(0, 0, frameSize)] = true →
      (startOk.dirty ++ [(0, 0, frameSize)]).all (covered sigStart [] startOk callProve) = true →
      x.rho < 2 ^ 32 → ¬ (c.cap ≠ 0 ∧ c.buf.toNat = 0) →
      Eventually (step1 Host.exe) (Final C b x) s1 := by
    intro S s1 hm hpc hok hcv hrho hbuf
    obtain ⟨hgw, h22, h23, hpub⟩ := start_ghosts he hr hso (σ := sigStart) (fun _ _ h ↦ h) rfl rfl
      hA hg66 hg67 hd
    refine prove_watched hc G hrb
      (next_edge he rfl hA hrt hdf hm hpc hok rfl hcv
      (fresh2_none (by decide)) (fun q hq ↦ ?_) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      fun hrt' hdf' _ ↦ ⟨hrt', hdf', hgw, hrho, h23, hbuf, h22, hpub⟩)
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
    exact toCall hm hpc (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)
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
            rw [hc] at h1' h2'
            exact ⟨h2', h1'⟩))
  · -- The call.
    have h1 := hcd.1
    have h3 := hcd.2.2.1
    beta_reduce at h1 h3
    rw [hbufc] at h1
    rw [eval_not, hrate] at h3
    exact toCall hm hpc (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)
      (by simpa using h3) fun h ↦ (by simpa using h1 : ¬ c.buf.toNat = 0) h.2

/-- **`started_final` with `H` held** at the call of `cpu::prove`. -/
theorem started_held (hc : c = b.watch H) (G : HeldHyps PR C b H x R) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH started (QStarted PR c x) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C b x) s := by
  have he : EntryHyp c x R := by rw [hc]; exact G.off.hyp G.he
  have hpl : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k := by rw [hc]; exact G.hp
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
      have hAb := at_base (P' := fun _ _ ↦ True) hc hA rfl (rt_held G.off hc (todo := []) (dh := s.data.dmem)
        ⟨σ', hn2, List.nodup_nil, fun _ h ↦ by cases h⟩) trivial
      rw [show c.k = b.k by rw [hc]; rfl] at hm hpc h4
      refine .done _ (exit_with G.he hAb rfl rfl rfl (by decide) hm hdf hpc (by heavy_decide)
        (L := 0) (F := 0) hg66 hg67 (by decide) fun hout _ ↦ entryPost_err henc hmf
          ⟨hI, hH, hAr, hNB, hNL, hS, hE, hV⟩ hs ?_ hout)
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
    exact startOk_held hc G hstep

/-- **`entry_final` with `H` held** at the call of `cpu::prove`. -/
theorem entry_held (G : HeldHyps PR C c H x R) :
    Eventually (step1 Host.exe) (Final C c x) ⟨c.m0, Host.addrOf c.k⟩ := by
  have he := G.he
  have hA := (entry_at he).toRel (rel := rtRel c.σ₀.own)
  refine At2.walk G.hp hA wEntry ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hA0 : entry.rs[0]? = some (17, frameSize + 8) := rfl
  have hfs : frameSize = 912 := rfl
  have := he.rsp
  have hbt := Ctx.base_toNat he
  obtain ⟨hstk, hinv, hla, -, hgot, -⟩ := he.rt
  have hn0 : RtNow c c.σ₀ c.m0.dmem := ⟨hinv, hla, hgot, fun _ h ↦ .inl h⟩
  have hrt0 : Rt c [] c.m0.dmem c.m0.dmem := ⟨c.σ₀, hn0, List.nodup_nil, fun _ h ↦ by cases h⟩
  obtain ⟨-, hk1, hsame⟩ := leaf_rt he rfl hA hm (lim := [(0, 0, frameSize)]) (by heavy_decide)
    rfl hrt0
  have hb0 : (entry.envAt c.k (gE c) c.m0).regions[0]? = some (c.base, frameSize + 8) :=
    base0 hA0 hA.fixed c.m0 _
  -- The leaf writes the frame only.
  have hframe : ∀ p, ¬ InRange (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) p →
      s1.data.dmem.get? p = c.m0.dmem.get? p := fun p hp ↦ hsame p fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
    simp only [List.mem_singleton] at hq
    subst hq
    dsimp only at hb h1 h2
    rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    have hs := stack_toNat he
    exact hp (by rw [inRange_iff (by omega)]; omega)
  have hn1 : RtNow c c.σ₀ s1.data.dmem := hn0.frame (hm.kept_ro hA.wf) fun a hne ↦
    (steady_lim he rfl hA.fixed (lim := [(0, 0, frameSize)]) rfl
      (Classical.byContradiction fun h ↦ hne (hsame a h))).calm
  have hrsp1 : rspOf s1.data = c.base := by
    rw [show c.base = c.base + BitVec.ofNat 64 0 by simp]
    exact leaf_ptr0 hA0 hA.fixed hm (by heavy_decide)
  have hrdi : reg s1.data .rdi = c.res := leaf_ptr0 hA0 hA.fixed hm (by heavy_decide)
  have hrsi : reg s1.data .rsi = c.inp := by
    rw [show reg s1.data .rsi = _ from hm.regs .rsi (.ptr 1 0) (by heavy_decide)]
    show (entry.envAt c.k (gE c) c.m0).base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (b := c.inp) (n := 192) (by rw [show (entry.envAt c.k (gE c) c.m0).regions =
      entry.regions (gE c) from rfl, entry_regions]; rfl)]
    simp
  have hb2 : (entry.envAt c.k (gE c) c.m0).base 2 = c.outp :=
    Env.base_eq (base2 rfl hA.fixed c.m0 _)
  have hrdx : reg s1.data .rdx = c.outp := by
    rw [show reg s1.data .rdx = _ from hm.regs .rdx (.ptr 2 0) (by heavy_decide)]
    show (entry.envAt c.k (gE c) c.m0).base 2 + BitVec.ofInt 64 0 = _
    rw [hb2]
    simp
  have hdf1 : s1.data.df = false := hm.df.trans he.df
  obtain ⟨⟨hsi, hso, -, -, -, -, -, -, -, -⟩, hnwS, hnwi, hnwo, -, -⟩ := objs_apart he
  have hres : ∀ p, InRange c.res 296 p →
      InRange (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) p :=
    fun p h ↦ stack_of_frame he (o := 48) (n := 296) (by omega) h
  have hscr : ∀ p, scratchRet s1.data c.S p →
      InRange (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) p := fun p h ↦ by
    unfold scratchRet at h
    rw [hrsp1] at h
    have hs := stack_toNat he
    rw [inRange_iff (by omega)] at h ⊢
    omega
  -- The held bytes of the hole are still unmapped at the call.
  have hh1 : ∀ q, H.F q → InHole q → (s1.data.dmem.get? q).isNone := fun q hq hh ↦ by
    rw [hframe q fun hx ↦ G.off.objs.range (b := (c.base - BitVec.ofNat 64 c.S, c.S + frameSize + 8))
      (by simp [Ctx.callObjs]) q hq hx]
    exact G.off.held.isNone hq hh
  have hpre : StartPre c.rt c.S (fun _ ↦ False) c.σ₀ x R c.buf c.cap s1.data := by
    refine ⟨rtpre_of he hn1 hk1 hrsp1, hdf1, ?_, ?_, fun q hq ↦ ?_, ?_, ?_, ?_, fun p hp ↦ ?_, ?_,
      fun _ h ↦ h.elim⟩
    · rw [hrsi]
      exact InputAt.congr he.input fun p hp ↦ hframe p (he.areas p hp).2.2.1
    · rw [hrdx]
      refine OutputAt.congr he.output (hm.kept_ro hA.wf) fun i hi ↦ hframe _ ?_
      exact not_inRange_of_apart (Apart.symm' hso) hnwo hnwS (by omega)
    · rw [hrdi, hrdx] at hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact callerObj_frame he hn1 hk1 hrsp1 (o := 48) (n := 296) (by omega) (by omega)
          (by omega) _ (List.mem_singleton_self _)
      · refine ⟨fun i hi ↦ hk1.getRt (held_outp he hi).2.1 (held_outp he hi).1,
          he.noWrap (c.outp, 32) (by simp [Ctx.objs]),
          fun i hi ↦ ⟨fun h ↦ (held_outp he hi).not_fresh (hn1.2.2.2 _ h), fun h ↦ ?_⟩⟩
        exact not_inRange_of_apart (Apart.symm' hso) hnwo hnwS hi (hscr _ h)
    · rw [hrdi, hrdx]
      exact apart_frame he (o := 48) (n := 296) (by omega) (by omega) hso
    · -- The slot lies in the stack, apart from the GOT slots.
      rw [hrdi]
      exact fun l hl i hi h ↦ he.gotApart _ objs_stack l hl i hi (hres _ h)
    · rw [hrdx]
      exact he.gotApart (c.outp, 32) (by simp [Ctx.objs])
    · obtain ⟨h1, -, h3, h4⟩ := he.areas p hp
      rw [hrdi, hrdx]
      exact ⟨h4, fun h ↦ h3 (hscr p h), fun h ↦ h3 (hres p h), h1⟩
    · -- The read-only data: apart from the whole stack at the entry, kept by the frame's writes.
      rw [hrdi, hrdx]
      refine he.statics.frame hframe (fun p hp ↦ hscr p hp) fun o' ho' p hp ↦ ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho'
      rcases ho' with rfl | rfl
      · exact .inl (hres p hp)
      · exact .inr ⟨(c.outp, 32), by simp [Ctx.objs], hp⟩
  -- The call.
  have hfx' : ∀ d, Fixed c.m0 frameSize (gC [] [] resS (entry.envAt c.k (gE c) c.m0) d) :=
    fun d ↦ ⟨fun r ↦ (gC_low _ d (by cases r <;> decide)).trans (hA.fixed.regs r), hA.fixed.ret,
      hA.fixed.base⟩
  refine Eventually.bind (At2.callS (Stp := AtAllocFailure) (H' := NoH) hA hm hpc
    (Pc := StartPre c.rt c.S (fun _ ↦ False) c.σ₀ x R c.buf c.cap)
    (Qc := StartPostLive PR c.rt c.S c.σ₀ x)
    (G.hstart c.σ₀ x R c.buf c.cap) hpre rfl (σ := []) (res := []) (resM := resS) (p := 6)
    (lim := [(0, 0, frameSize)]) (clim := [(0, 48, 344), (2, 16, 32)]) (cp := [])
    (Rc := Rc c c.σ₀ (fun _ ↦ False) s1.data) (B := started) (P' := QStartedLive PR c H x)
    (by heavy_decide) ?_) fun s2 h ↦ ?_
  · intro s2 hq
    obtain ⟨σ', ⟨⟨hrp, hown'⟩, hdf2, hout2, hpost⟩, hkl, hnl, hhk⟩ := hq
    rw [hrdi, hrdx] at hrp hpost
    rw [hrdx] at hout2
    have hn2 : RtNow c σ' s2.data.dmem := rtNow_post hrp hn1.2.2.2 hk1 fun a ha _ hns hsome ↦ by
      rcases hown' a ha with h | h
      · exact absurd h hns
      · rw [Option.isNone_iff_eq_none.mp h] at hsome
        cases hsome
    have hzero : ∀ o, (o = 16 ∨ o = 24) → WordAt (fun _ ↦ True) s2.data.dmem (at' c.outp o) 0 →
        word s2.data.dmem ((entry.envAt c.k (gE c) c.m0).base 2 + BitVec.ofNat 64 o) = 0#64 :=
      fun o _ hw ↦ by
        rw [hb2]
        have hmap : Mapped s2.data.dmem (c.outp + BitVec.ofNat 64 o) 8 := fun i hi ↦ by
          rw [hw.2.1 i (by simp [leBytes]; omega)]
          rfl
        rw [word_eq hmap, natAt_wordOf hw]
    refine ⟨callEff_rt he rfl rfl hA hrp hn1.2.2.2 hk1 hrsp1 (G := fun _ ↦ False)
        (fun a h ↦ .inl ?_) (fun _ h ↦ h.elim) (fun r' b n h6 hr' ↦ absurd (regions_lt hr') (by
          show ¬ r' < 6
          omega)),
      fun _ hcd ↦ (List.not_mem_nil hcd).elim, fresh2_none (by decide),
      fun _ hq ↦ (List.not_mem_nil hq).elim,
      by rw [show started.bounds = [alignFactAt 0 344 16] from rfl]; exact align344 he rfl (hfx' _),
      fun a h ↦ .inl (covered_all (ex := exOf [] resS) (gC_gok _ _ _ _ _) (by heavy_decide)
        (h.elim id False.elim)),
      hdf2, hzero 16 (.inl rfl) hout2.1, hzero 24 (.inr rfl) hout2.2, c.σ₀, s1.data, σ', hn1,
      hk1, hn2, hpost, ⟨⟨fun l hl ↦ (G.off.held.hid l hl).1, G.off.held.vis, G.off.held.threads⟩, hh1⟩,
      ⟨fun l hl ↦ hkl l (G.off.held.hid l hl).1, fun l hl hL i hi hq ↦ ?_,
        hrp.2.2.2.2.2.2.1.trans G.off.held.threads.1, hrp.2.2.2.2.2.2.2.trans G.off.held.threads.2⟩,
      fun q hq hh ↦ hhk q hh (hh1 q hq hh)⟩
    -- The call's writes: the slot and the output's `length` and `fault_pc`.
    · rcases h with h | h | h
      · refine ⟨(0, 48, 344), by simp, c.base, frameSize + 8, hb0, ?_⟩
        unfold Ctx.res at h
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat _ _ (by omega)] at h
        dsimp only
        constructor <;> omega
      · refine ⟨(2, 16, 32), by simp, c.outp, 32, base2 rfl hA.fixed c.m0 _, ?_⟩
        unfold NoWrap at hnwo
        rw [at', inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat _ _ (by omega)] at h
        dsimp only
        constructor <;> omega
      · exact h.elim
    -- A block live after the call has no held byte.
    · have hl' := hl
      rcases hnl l hl with hl | hl
      · exact G.off.held.vis l hl hL i hi hq
      · have hm := (hn2.2.1.2.2 l hl').1 i hi
        by_cases hh : InHole (l.1 + BitVec.ofNat 64 i)
        · exact isNone_not_some (hhk _ hh (hh1 _ hq hh)) hm
        · rcases hl i hi with hx | hx
          · exact G.off.held.own _ hq hh hx
          · exact isNone_not_some hx (hk1.getRt (G.off.held.own _ hq hh) (G.off.held.isSome hq hh))
  · rcases h with h | h
    · exact started_held rfl G (at_watch h rfl h.p.hole (h.p.watch G.off))
    · exact .done _ (.inr h)

/-- **`leanvm_prover_prove`'s machine proof with `H` held** at the call of `cpu::prove`: `entry_spec`'s conclusion. -/
theorem entry_held_spec (G : HeldHyps PR C b H x R) :
    Eventually (step1 Host.exe) (Final C b x) ⟨b.m0, Host.addrOf b.k⟩ := entry_held G

/-- **From the entry to `prove_execution`'s, `H` is held**: `entry_held_spec` with `cpu::prove`'s contract from
`cpu_prove_held`. The premise on `prove_execution` may use `HeldAt` at its entry. -/
theorem entry_execution_held {XR : ExecRepr Trace Block} {Sc k : Nat} (he : EntryHyp b x R) (hoff : HoldEntry b H R)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hp' : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hstart : StartSpecLive PR b.rt b.S)
    (hex : ExecuteWithSpec PR C XR (b.rt.hold H) Sc x) (hpe : ProveExecutionHeld H PR C XR b.rt Sc x)
    (hmc : MemcpySpec Sc) (hfree : FreeSpec b.rt Sc) (hS : Sc + 1024 ≤ b.S) (hfree' : FreeSpec b.rt b.S)
    (hdrop : ProgramDropSpec PR b.rt b.S) (hmemcpy : MemcpySpec b.S) :
    Eventually (step1 Host.exe) (Final C b x) ⟨b.m0, Host.addrOf b.k⟩ :=
  entry_held_spec ⟨he, hoff, hp, hstart, cpu_prove_held hp' hex hpe hmc hfree hS, hfree', hdrop, hmemcpy⟩

end

end

#guard_axioms entry_held_spec
#guard_axioms entry_execution_held

end ProverAsm.Contract.Prove
