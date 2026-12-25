module

public import ProverX64V3Clmul.Ntt.Transform.SpecHo
public import ProverAsm.Contract.Commit.TransformEntry

/-!
# The hand-over's entry facts, from `TransformEntry`

`Call.HoOpen` lists what the hand-over's segment needs beyond `TransformPre`. This file proves its entry facts from
`TransformEntry`, the extra precondition of `TransformSpecAt`, which each caller of `transform` proves:

- `Call.ho_slot` (`hslot`), `Call.ho_slotR4` (`hs4`), `Call.ho_slotW` (`hsW`): the sink's `call` slot;
- `Call.ho_freshRs` (`hFrs`), `Call.ho_freshOff` (`hF`), `Call.ho_freshArg` (`hFA`): `Fresh` off what `transform` keeps;
- `Call.ho_JArg` (`hJA`): the sink's bytes off the arguments;
- `Call.ho_heapOff` (`hE`): the heap's blocks at the entry;
- `Call.ho_route`: the sink's facts at the branch it takes (`HoLinOk`, `HoRealIn` and `HoGuard`, or `HoRFOk` and
  `HoGuardRF`), rev 6's clauses and the guard among them;
- `Call.ho_stack`: the stack bounds, from `TransformFits`.

`Call.hoOpen_of_entry`: `Call.HoOpen` from these, the hand-over closure's contract, the futex wake's, `drain`'s for
the two routes and the trampoline's part of the linearizable route.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs ProverAsm.Contract.Commit.TransformFacts
open ProverAsm.Contract.Commit.SinkRealized
open LeanVM.Parameters ProverX64V3Clmul.DispKit

@[expose] public section

/-- The entry's facts for a call, the table's buffers at `ev` and `tb`. -/
abbrev Call.EntryAt [Kraken.Labels] (c : Call) (jt : Label × List UInt8) (ev tb : BitVec 64) : Prop :=
  TransformEntryAt c.exe c.rt c.S c.Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H jt ev tb c.m0

section
variable [Kraken.Labels] {c : Call} {ev tb : BitVec 64}

/-- The sink's `call` slot is one of the entry's read-only regions. -/
theorem Call.slot_mem {jt : Label × List UInt8} : (c.slotA, 8) ∈ entryRo c.a jt := List.mem_cons_self

/-- An argument's region is one of the entry's writable regions. -/
theorem Call.arg_mem {r : BitVec 64 × Nat} (hr : r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb) :
    r ∈ entryRw c.sc c.a ev tb c.m0 :=
  List.mem_cons_of_mem _ (List.mem_append_left _ hr)

/-- The dispatcher's `IN_TASK` byte is one of the entry's writable regions. -/
theorem Call.it_mem : (c.itA, 1) ∈ entryRw c.sc c.a ev tb c.m0 :=
  List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)

/-- A byte of the cuts' argument regions is a byte of the entry's writable regions. -/
theorem Call.argR_rw (h : Pre c) {q : BitVec 64} (hq : c.ArgR q) : InRegions (entryRw c.sc c.a ev tb c.m0) q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev', tb', -, hrdx, -, -, -, -, -, -, -, -, hr8, -⟩ := h.pre
  rcases hq with hq | hq | hq | hq | hq
  · exact ⟨_, List.mem_cons_self, hq⟩
  · rw [hrdx] at hq
    exact ⟨(c.a.win, windowBytes), Call.arg_mem (by simp [TransformArgs.regions]), by
      unfold InRange windowBytes at *; dsimp only at hq ⊢; omega⟩
  · exact ⟨(reg c.m0 .rsi, nttBytes), Call.arg_mem (by simp [TransformArgs.regions, nttRegions]), hq⟩
  · rw [hr8] at hq
    exact ⟨(c.a.src, 32), Call.arg_mem (by simp [TransformArgs.regions]), hq⟩
  · exact ⟨(reg c.m0 .rdi, 48), Call.arg_mem (by simp [TransformArgs.regions]), hq⟩

omit [Kraken.Labels] in
/-- A byte `transform` writes for its caller is in one of its arguments' regions. -/
theorem Call.wr_arg {q : BitVec 64} (hq : c.Wr q) :
    ∃ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb, InRange r.1 r.2 q := by
  rcases hq with hq | hq | hq
  · exact ⟨(reg c.m0 .rdi, 48), by simp [TransformArgs.regions], hq⟩
  · exact ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)), by simp [TransformArgs.regions], hq⟩
  · exact ⟨(c.a.src, 32), by simp [TransformArgs.regions], hq⟩

variable {jt : Label × List UInt8}

/-- A byte of a writable region is one that `transform` keeps. -/
theorem Call.held_rw {q : BitVec 64} (hq : InRegions (entryRw c.sc c.a ev tb c.m0) q) :
    Held c.S c.T c.pool c.wp c.cell c.sc c.a jt ev tb c.m0 q :=
  let ⟨r, hr, hin⟩ := hq
  .inr (.inl ⟨r, List.mem_append_left _ hr, hin⟩)

/-- A byte of the sink's `call` slot is one that `transform` keeps. -/
theorem Call.held_slot {q : BitVec 64} (hq : InRange c.slotA 8 q) :
    Held c.S c.T c.pool c.wp c.cell c.sc c.a jt ev tb c.m0 q :=
  .inr (.inl ⟨_, List.mem_append_right _ Call.slot_mem, hq⟩)

end

section
variable [Host] {c : Call} {jt : Label × List UInt8} {ev tb : BitVec 64}

/-! ## The slot -/

/-- **The sink's `call` slot is none of the sink's bytes** (`hslot`). -/
theorem Call.ho_slot (hE : c.EntryAt jt ev tb) : ∀ p, InRange c.slotA 8 p → ¬ c.J p :=
  fun p hp ↦ hE.slotJ p hp

/-- **The slot's facts** (`hs4`): apart from the stack, the runtime, the GOT slots and `IN_TASK`, in no worker's
scratch, and none of the bytes a dispatch reads. -/
theorem Call.ho_slotR4 (hE : c.EntryAt jt ev tb) : c.SlotR4 := by
  refine ⟨⟨fun r hr ↦ ?_, List.pairwise_pair.mpr (hE.rw.cross Call.slot_mem Call.it_mem)⟩, fun p hp ⟨r, hr, hin⟩ ↦ ?_,
    fun q hq hin ↦ hE.shared q hq ⟨_, List.mem_append_right _ Call.slot_mem, hin⟩⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hE.rw.entry (List.mem_append_right _ Call.slot_mem)
    · obtain rfl := List.mem_singleton.mp hr
      exact hE.rw.entry (List.mem_append_left _ Call.it_mem)
  rw [List.mem_singleton.mp hr] at hin
  exact hE.scr p hp ⟨_, List.mem_append_right _ Call.slot_mem, hin⟩

/-- **`transform` writes none of the slot's bytes** (`hsW`). -/
theorem Call.ho_slotW (hE : c.EntryAt jt ev tb) : ∀ p, InRange c.slotA 8 p → ¬ c.Wr p := by
  intro p hp hw
  obtain ⟨r, hr, hin⟩ := Call.wr_arg (ev := ev) (tb := tb) hw
  exact not_both_of_apart (hE.rw.cross' (Call.arg_mem hr) Call.slot_mem) (hE.rw.1.1 r (Call.arg_mem hr)).1.1
    (hE.rw.entry (List.mem_append_right _ Call.slot_mem)).1.1 hin hp

/-! ## `Fresh`, the sink's bytes and the heap -/

/-- **`Fresh` holds no byte the dispatches keep** (`hF`). -/
theorem Call.ho_freshOff (hE : c.EntryAt jt ev tb) : c.FreshOff := by
  rintro p hm (hp | rfl | hp)
  · exact hE.fresh p hm (.inl hp)
  · exact hE.fresh _ hm (Call.held_rw ⟨_, Call.it_mem, ProverX64V3Clmul.DispKit.inRange_self _⟩)
  · exact hE.fresh p hm (.inr (.inr hp))

/-- **`Fresh` holds no mapped byte of the arguments** (`hFA`). -/
theorem Call.ho_freshArg (h : Pre c) (hE : c.EntryAt jt ev tb) :
    ∀ q, c.ArgR q → (c.m0.dmem.get? q).isSome → ¬ c.j.Fresh q :=
  fun q hA hm ↦ hE.fresh q hm (Call.held_rw (Call.argR_rw h hA))

/-- **The sink's bytes are off the stack argument and the window's and the table's headers** (`hJA`). -/
theorem Call.ho_JArg (h : Pre c) (hE : c.EntryAt jt ev tb) :
    ∀ q, c.J q → ¬ InRange (off (rspOf c.m0) 8) 8 q ∧ ¬ InRange (reg c.m0 .rdx) 33 q ∧
      ¬ InRange (reg c.m0 .rsi) 48 q :=
  fun q hJ ↦ ⟨fun h1 ↦ hE.offJ q (Call.argR_rw h (.inl h1)) hJ, fun h1 ↦ hE.offJ q (Call.argR_rw h (.inr (.inl h1))) hJ,
    fun h1 ↦ hE.offJ q (Call.argR_rw h (.inr (.inr (.inl h1)))) hJ⟩

/-- **The heap's blocks at the entry** (`hE`): off `IN_TASK`, the statics a dispatch reads, the arguments and the
sink's `call` slot. -/
theorem Call.ho_heapOff (h : Pre c) (hE : c.EntryAt jt ev tb) : c.HoEntryHeapOff :=
  fun q hq ↦ ⟨fun he ↦ hE.heap q (Call.held_rw ⟨_, Call.it_mem, by
      rw [he]; exact ProverX64V3Clmul.DispKit.inRange_self _⟩) hq,
    fun hs ↦ hE.heap q (.inr (.inr (.inl (.inr hs)))) hq, fun hA ↦ hE.heap q (Call.held_rw (Call.argR_rw h hA)) hq,
    fun hs ↦ hE.heap q (Call.held_slot hs) hq⟩

/-- **`Fresh` is off the hand-over's job's regions** (`hFrs`): its frame, the slot, the window's words. -/
theorem Call.ho_freshRs (h : Pre c) (hE : c.EntryAt jt ev tb)
    (hw : ∀ p, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) p → ¬ c.j.Fresh p) :
    ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p := by
  have fr : ∀ {o n : Nat}, o + n ≤ 632 → ∀ {p}, InRange (c.tpB + BitVec.ofNat 64 o) n p → ¬ c.j.Fresh p :=
    fun hon _ hin ↦ hE.fresh _ (h.entry_frame_mapped (h.frame_sr hon hin)) (.inl (h.frame_sr hon hin))
  rintro p ⟨r, hr, hin⟩
  simp only [HandOver.HoArgs.rs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fr (o := 176) (n := 8) (by decide) hin
  · exact fr (o := 88) (n := 16) (by decide) hin
  · exact fr (o := 296) (n := 8) (by decide) hin
  · exact fr (o := 216) (n := 24) (by decide) hin
  · exact fr (o := 328) (n := 32) (by decide) hin
  · exact fr (o := 128) (n := 8) (by decide) hin
  · exact fr (o := 152) (n := 1) (by decide) hin
  · exact hE.fresh p ((Call.ho_slotR4 hE).argSafe h hin).mapped (Call.held_slot hin)
  · exact hw p hin

/-- The hand-over's job's regions hold no byte of a worker's `SCRATCH` cell. -/
theorem Call.ho_cellsRs (h : Pre c) (hE : c.EntryAt jt ev tb) : ∀ p, InRegions c.hoArgs.rs p → ¬ c.cellsF p := by
  have fr : ∀ {o n : Nat}, o + n ≤ 632 → ∀ {p}, InRange (c.tpB + BitVec.ofNat 64 o) n p → ¬ c.cellsF p :=
    fun hon _ hin ⟨i, hi, hc⟩ ↦ (h.safe_stack (h.frame_sr hon hin)).noScr.1 i hi hc
  rintro p ⟨r, hr, hin⟩
  simp only [HandOver.HoArgs.rs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fr (o := 176) (n := 8) (by decide) hin
  · exact fr (o := 88) (n := 16) (by decide) hin
  · exact fr (o := 296) (n := 8) (by decide) hin
  · exact fr (o := 216) (n := 24) (by decide) hin
  · exact fr (o := 328) (n := 32) (by decide) hin
  · exact fr (o := 128) (n := 8) (by decide) hin
  · exact fr (o := 152) (n := 1) (by decide) hin
  · exact fun ⟨i, hi, hc⟩ ↦ ((Call.ho_slotR4 hE).argSafe h hin).noScr.1 i hi hc
  · exact fun ⟨i, hi, hc⟩ ↦ (h.argSafe (.inl hin)).noScr.1 i hi hc

/-! ## The sink's facts, on the branch it takes -/

/-- **The sink's realization of the hand-over's claims' steps with a trampoline's frames** (`SinkStepsRealizedIn`), at
the witnesses `x`: the atomic words and the bytes `Wj` the calls write are the job's, `Wj` off `transform`'s tables; the
model's new heap blocks (`Place`) are bytes of the hole, which is unmapped at the entry unless the job's heap has a byte
there. The trampoline's part (`Call.HoTramp`) is proved from it. -/
def Call.HoRealIn (c : Call) (x : HoLinW) : Prop :=
  (∀ d q, InWords (x.L d) q → JobByte c.J c.H d q) ∧ ∃ Place Wj : BitVec 64 → Prop,
    (∀ q, Wj q → c.J q ∧ ¬ InRegions (tableRegions transformTables) q) ∧
    (∀ p, Place p → InHole p) ∧ (HoleUnmapped c.m0.dmem ∨ ∃ p, ProverAsm.Statement.Commit.X64.HeapAt c.H c.m0.dmem p) ∧
      SinkStepsRealizedIn Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T (c.a.windowRows / 2 ^ c.kL) c.a.firstRow c.kL
        (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O Place Wj x.steps x.l0 c.preS c.j.Same

/-- **The sink's facts on its branch** (`SinkFrames`): the linearizable branch's witnesses with rev 6's clauses, the
guard and the realization of the claims' steps; or the race-free branch's, with its guard. -/
theorem Call.ho_route (h : Pre c) (hE : c.EntryAt jt ev tb) (hexe : c.exe = Host.exe)
    (hw : ∀ p, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) p → ¬ c.j.Fresh p) :
    (∃ x : HoLinW, c.HoLinOk x ∧ c.HoGuard ∧ c.HoRealIn x) ∨ ∃ x : HoRFW, c.HoRFOk x ∧ c.HoGuardRF x := by
  have hJrs := Call.ho_rsJ h (Call.ho_slot hE)
  have hFrs := Call.ho_freshRs h hE hw
  have hCrs := Call.ho_cellsRs h hE
  obtain ⟨B, P, W, R, hu, hcf, hB, hif, his, hrsm, hff, -, hWJ, hP, hHS, hHF, hr⟩ := hE.sink
  have hHs : ∀ d d', c.j.Same d d' → c.hoArgs.HeapOff d → c.hoArgs.HeapOff d' := fun d d' hs ho p hp hr ↦
    (hHS d d' hs p hp).elim (fun h1 ↦ ho p h1 hr) fun h1 ↦ hFrs p hr h1
  have hHf : ∀ d d', c.hoArgs.HeapOff d → Kept d d' → SameOutside d d' c.cellsF → c.hoArgs.HeapOff d' :=
    fun d d' ho _ hso p ⟨b, hb, hin⟩ ↦ ho p ⟨b, (congrArg (b ∈ ·) (hHF d d' hso)).mp hb, hin⟩
  rcases hr with ⟨A, hBe, hrace, hat, hcom, hrf, hHW⟩ |
      ⟨Loc, steps, l0, L, O, Place, Wj, hlin, hrs, hifB, hst, hL, hO, hWj, hLJ, hPl, hd0, hreal⟩
  · have hx : c.HoRFOk ⟨B, P, W, R, A⟩ :=
      ⟨hu, hcf, hBe, hif, his, hrsm, hff, fun cl p hp ↦ (hWJ cl p hp).1, hrace, hat, hcom, hrf, hP⟩
    exact .inr ⟨_, hx, Call.hoGuardRF_of hx hJrs hFrs hCrs hHs hHf fun d d' ho _ hso p ⟨b, hb, hin⟩ ↦
      ho p ⟨b, (congrArg (b ∈ ·) (hHW d d' hso)).mp hb, hin⟩⟩
  · have hx : c.HoLinOk ⟨B, P, W, R, Loc, steps, l0, L, O⟩ :=
      ⟨hu, hcf, fun d p hp ↦ (hB d p hp).1, hifB, his, hrsm, hff, fun cl p hp ↦ (hWJ cl p hp).1, hrs, hlin, hL, hO,
        fun d p hp ↦ (hB d p hp).2, hP, fun cl f hf s ↦ (hst cl f hf s).1, fun cl f hf s ↦ (hst cl f hf s).2⟩
    exact .inl ⟨_, hx, Call.hoGuard_of hx.eff hJrs hFrs hCrs hHs hHf,
      fun d q hq ↦ (hLJ d q hq).imp_left fun h ↦ (hWj q h).1, Place, Wj,
      fun q h ↦ ⟨(hWj q h).1, fun ⟨r, hr, hin⟩ ↦ (hWj q h).2
        ⟨r, List.mem_append_left _ (List.mem_append_right _ hr), hin⟩⟩, hPl, hd0, hexe ▸ hreal⟩

/-! ## The stack -/

/-- **The hand-over's stack bounds** (`hSd`, `hSs`): `32` bytes above the sink's stack for the closure, within
`transform`'s (`TransformFits`). -/
theorem Call.ho_stack {rt : Runtime} {S Ss : Nat} {cell tb0 : BitVec 64} {o : Nat}
    (hc : c.Of rt S Ss cell tb0 o) :
    c.Ss + 32 ≤ Ss + 32 ∧ Ss + 32 + drainFrame + 8 + fsz ≤ c.S := by
  have hf := hc.fits
  rw [hc.hS, hc.hSs]
  unfold TransformFits at hf
  unfold fsz
  omega

/-- **The hand-over's open premises, closed but for the callees**: `Call.HoOpen` with `Ss + 32` bytes of stack for the
claims, from the entry's facts (`TransformEntry`), the hand-over closure's contract (`hho`), the futex wake's (`hfw`),
`drain`'s for the linearizable route (`hdl`) and the race-free one (`hrf`) and
the trampoline's part of the linearizable route (`hT`), from the sink's realization (`Call.HoRealIn`). -/
theorem Call.hoOpen_of_entry (h : Pre c) {rt : Runtime} {S Ss : Nat} {cell tb0 : BitVec 64} {o k Sw : Nat}
    (hc : c.Of rt S Ss cell tb0 o) (hE : c.EntryAt jt ev tb)
    (hho : HandOverSpec c.rt (Ss + 32) c.Ss c.cell c.sc.tbs c.sc.off) (hfw : FutexWakeSpec Sw)
    (hSw : Sw + 8 + fsz ≤ S) (hdl : DrainSpecLinearizable c.rt (Ss + 32) c.cell c.sc.off)
    (hrf : DrainSpecRaceFree c.rt (Ss + 32) c.cell c.sc.off)
    (hT : ∀ x : HoLinW, c.HoLinOk x → c.HoRealIn x →
      ∀ g st w0 st', At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st →
        AtDrain hoK k (c.kctx w0) c.hoN (Ss + 32) st.data st' →
        c.HoTramp (Ss + 32) x (c.hoRt st.data).1 (c.hoRt st.data).2 st'.data) :
    c.HoOpen k (Ss + 32) Sw where
  hho := hho
  hw := hfw
  hSd := (Call.ho_stack hc).2
  hSw := by rw [hc.hS]; exact hSw
  hSs := (Call.ho_stack hc).1
  hslot := Call.ho_slot hE
  hs4 := Call.ho_slotR4 hE
  hsW := Call.ho_slotW hE
  hFrs := Call.ho_freshRs h hE hc.composes.2
  hF := Call.ho_freshOff hE
  hJA := Call.ho_JArg h hE
  hFA := Call.ho_freshArg h hE
  hE := Call.ho_heapOff h hE
  route := (Call.ho_route h hE hc.hexe hc.composes.2).imp
    (fun ⟨x, hx, hg, hR⟩ ↦ ⟨hdl, x, hx, hg, hT x hx hR⟩) fun ⟨x, hx, hg⟩ ↦ ⟨hrf, x, hx, hg⟩

end

#guard_axioms Call.hoOpen_of_entry

end

end ProverX64V3Clmul.Ntt.Transform
