module

public import ProverAsm.Contract.Prove.HoldStarted
import ProverAsm.Heavy

/-!
# What Prove's return with an error of the input leaves for the next call

`FinalK` says of a return before `cpu::prove`'s call what the caller of one call needs: the status, the output and the frame. It names no state of the runtime, so nothing of the ready state.
Here the same walk keeps it:

- `HoldSet.hidden`, `Ctx.hide`: the entry whose runtime hides the held blocks. The second drop loop gives blocks back, so the runtime that watches `H.LiveOk` has no contract of `free` for
  each block; this one has (`FreeSpec.hide`). The bytes that the image fixes are not in it, since the entry reads its jump tables there;
- `started_return`: from `start`'s return to `cpu::prove`'s call, or to the entry's return with `H` held (`EndHeld`), or to a failed allocation;
- **`prove_to_return`**: from Prove's entry to `cpu::prove`'s call, or to a return with `ReturnKept`, or to a failed allocation.

`hdrop` asks the program's drop for each runtime with a contract of `free`: `programDrop_spec` gives it.
-/

namespace ProverAsm.Contract.Prove

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverX64V3Clmul.Shim
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverX64V3Clmul.Shim.StartK (StartSpecK StartLeaves startWrites startBlocks keysCell)
open EntryImage

@[expose] public section

/-- The held bytes of the hole and of the hidden blocks of `H`. -/
def _root_.ProverAsm.Runtime.HoldSet.hidden (H : HoldSet) : HoldSet := { H with F := fun q ↦ H.F q ∧ (InHole q ∨ InRegions H.L q) }

/-- No live block has a held byte. -/
def NoMeet (H : HoldSet) (σ : RtState) : Prop := ∀ l ∈ σ.live, ∀ i < l.2, ¬ H.F (l.1 + BitVec.ofNat 64 i)

/-- **The entry `b` with the runtime that owns the hidden blocks of `H`**, and shows no block with a held byte. -/
def _root_.ProverX64V3Clmul.Shim.Ctx.hide (b : ProverX64V3Clmul.Shim.Ctx) (H : HoldSet) : ProverX64V3Clmul.Shim.Ctx := { b with rt := (b.rt.hold H.hidden).watch (NoMeet H), σ₀ := b.σ₀.hold H.hidden }

/-- **The entry's end with `H` held**, with the runtime at some state. -/
def EndHeld [Host] {Trace Block : Type} (C : Callees (EntryTypes Trace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (H : HoldSet) (x : Input) (st : MachineState) : Prop :=
  Final C b x st ∧ (AtAllocFailure st ∨ st.pc = retOf b.m0 ∧ ∃ r, RtNow b r st.data.dmem ∧ Held H r st.data.dmem)

/-- **What a return of Prove before `cpu::prove`'s call leaves in the process**, at the state `m` with the runtime at `σ`, for a call from `b` with the ready state's memory `M`:

- `inv`, `live`, `got`: the runtime;
- `ready`, `safe`, `mapped`, `hole`: the ready state with `M` and the buffers of `TABLES` that are there, and with `TABLE`, whose bytes `t` names;
- `image`, `fixed`: the image and the dispatcher's thread-locals are mapped and off the runtime and the heap; the image's fixed bytes are as at the entry;
- `extra`: more bytes `X` of the program, which are so at the entry, are as there and off the runtime and the heap. -/
structure ReturnKept [Kraken.Labels] (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off : Nat) (M X : BitVec 64 → Prop) (t : Option ProverX64V3Clmul.Hints.GPowHdr) (σ : RtState)
    (m : MachineData) : Prop where
  inv : b.rt.Inv σ m.dmem
  live : LiveApart σ m.dmem
  got : GotSlots σ m.dmem
  ready : ReadyCall σ tb cell off (withTables M m.dmem) t m.dmem
  safe : MemSafe proveImageAll σ (withTables M m.dmem)
  mapped : ∀ p, withTables M m.dmem p → (m.dmem.get? p).isSome
  hole : HoleUnmapped m.dmem
  image : ∀ r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb, Mapped m.dmem r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ∀ c ∈ σ.live, ¬ InRange c.1 c.2 q
  fixed : ∀ q, InRegions proveImageAll.fixed q → m.dmem.get? q = b.m0.dmem.get? q
  extra : ∀ q, X q → m.dmem.get? q = b.m0.dmem.get? q ∧ (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ∀ c ∈ σ.live, ¬ InRange c.1 c.2 q

end

public section

section
variable [Host] {rt : Runtime} {H : HoldSet} {S : Nat}

/-- `free` at a runtime whose states meet `X`, if `X` stays when blocks are given back. -/
theorem _root_.ProverAsm.Runtime.FreeSpec.watch {X : RtState → Prop} (h : FreeSpec rt S) (hX : ∀ σ σ' : RtState, σ'.live ⊆ σ.live → X σ → X σ') : FreeSpec (rt.watch X) S :=
  fun σ n m ⟨⟨hp, hb⟩, h1⟩ ↦ by
    obtain ⟨hp, hx⟩ := rtPre_watch.1 hp
    refine (h σ n m ⟨⟨hp, hb⟩, h1⟩).mono fun _ ⟨a, b, ⟨σ', hA, hh⟩, c⟩ ↦ ⟨a, b, ⟨σ', ?_, hh⟩, c⟩
    rcases hA with ⟨e, hA, hl⟩ | ⟨e, hA, hl⟩
    · exact .inl ⟨e, rtPostRel_watch.2 ⟨hA, hX _ _ (fun _ h ↦ hl ▸ h) hx⟩, hl⟩
    · exact .inr ⟨e, rtPostRel_watch.2 ⟨hA, hX _ _ (by rw [hl]; exact List.erase_subset) hx⟩, hl⟩

theorem _root_.ProverAsm.Runtime.FreeSpec.hide {b : ProverX64V3Clmul.Shim.Ctx} (h : FreeSpec b.rt S) : FreeSpec (b.hide H).rt S :=
  h.hold.watch fun _ _ hs hx l hl ↦ hx l (hs hl)

end

section
variable [Host] {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {b c : ProverX64V3Clmul.Shim.Ctx} {x : Input}
  {H : HoldSet} {Q : List HeapBlock → Prop} {R : BitVec 64 → Prop} {r : Run} {σ : RtState} {d : DataMem}

omit [Host] in
theorem _root_.ProverAsm.Runtime.Held.hidden (h : Held H σ d) : Held H.hidden σ d where
  same q hq := h.same q hq.1
  mapped q hq := h.mapped q hq.1
  hole q hq := h.hole q hq.1
  own q hq := h.own q hq.1
  vis l hl hL i hi hq := h.vis l hl hL i hi hq.1
  hid l hl := ⟨(h.hid l hl).1, (h.hid l hl).2.1, fun i hi ↦ ⟨⟨((h.hid l hl).2.2 i hi).1, .inr ⟨l, hl, inRange_offset hi⟩⟩, ((h.hid l hl).2.2 i hi).2⟩⟩
  disj := h.disj
  threads := h.threads

/-- **The entry's state with the hidden blocks**, which have no byte of the input's areas and of the jump tables. -/
theorem HoldEntry.hide (K : HoldEntry b H R) (he : EntryBase b x R) (hL : ∀ q, InRegions H.L q → ¬ R q ∧ ¬ InRange b.jt 20 q ∧ ¬ InRange b.hjt 64 q) :
    EntryBase (b.hide H) x R := by
  have jt : ∀ {a : BitVec 64} {n : Nat}, Mapped b.m0.dmem a n → (∀ q, InRegions H.L q → ¬ InRange a n q) → ∀ i < n, ¬ H.hidden.F (a + BitVec.ofNat 64 i) := fun hm h i hi hx ↦
    hx.2.elim (fun hh ↦ K.mapped_off (hm i hi) ⟨hx.1, hh⟩) fun hh ↦ h _ hh (inRange_offset hi)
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
      · exact jt he.jt.1 (fun q hq ↦ (hL q hq).2.1) i hi hx
      · exact K.objs (b.buf, b.cap) (by simp [Ctx.callObjs]) i hi hx.1
    gotApart := he.gotApart
    hintsJt := he.hintsJt
    hintsJtApart := he.hintsJtApart
    hintsJtOwn := fun i hi hx ↦ hx.elim (he.hintsJtOwn i hi) (jt he.hintsJt.1 (fun q hq ↦ (hL q hq).2.2) i hi)
    hintsJtGot := he.hintsJtGot
    areas := fun p hp ↦
      have ⟨h1, h2, h3, h4⟩ := he.areas p hp
      ⟨h1, h2, h3, fun hx ↦ hx.elim h4 fun hx ↦ hx.2.elim (K.areas p hp hx.1) fun hh ↦ (hL p hh).1 hp⟩
    got := gotSlots_hold he.got fun l hl i hi hq ↦ K.got l hl i hi hq.1
    gotStack := he.gotStack }

theorem rtNow_hide (K : HoldEntry b H R) (hn : RtNow b σ d) (hH : Held H σ d) : RtNow (b.hide H) (σ.hold H.hidden) d :=
  ⟨⟨⟨σ, rfl, hn.1, hH.hidden⟩, fun l hl ↦ hH.vis l (mem_hold.mp hl).1 (mem_hold.mp hl).2⟩, liveApart_hold hn.2.1 hH.hidden,
    gotSlots_hold hn.2.2.1 fun l hl i hi hq ↦ K.got l hl i hi hq.1, fun a ho ↦ ho.elim (fun ho ↦ (hn.2.2.2 a ho).imp_left .inl) fun ho ↦ .inl (.inr ho)⟩

theorem rtNow_unhide (K : HoldEntry b H R) (h : RtNow (b.hide H) σ d) : ∃ r, RtNow b r d ∧ H.LiveOk r ∧ (∀ q, H.F q → InHole q → (d.get? q).isNone) ∧
    ∀ q, H.hidden.F q → d.get? q = b.m0.dmem.get? q := by
  obtain ⟨⟨⟨r, rfl, h1, hH⟩, hX⟩, h2, h5, h8⟩ := h
  refine ⟨r, ⟨h1, liveApart_unhold h2 hH, (gotSlots_unhold h5 hH).1, fun a ho ↦ ?_⟩, ⟨fun l hl ↦ (hH.hid l hl).1, fun l hl hL ↦ hX l (mem_hold.mpr ⟨hl, hL⟩), hH.threads⟩,
    fun q hq hh ↦ hH.isNone ⟨hq, .inl hh⟩ hh, fun q hq ↦ (hH.same q hq).trans (congrArg (·.get? q) K.mem)⟩
  rcases h8 a (.inl ho) with (hx | hx) | hx
  · exact .inl hx
  · by_cases hh : InHole a
    · exact .inr (K.held.isNone hx.1 hh)
    · exact (hH.own a hx hh ho).elim
  · exact .inr hx

/-- **The second drop loop's entry at the hidden runtime**, from the watched one. -/
theorem bad_hide (K : HoldEntry b H R) (he : EntryBase b x R) (hL : ∀ q, InRegions H.L q → ¬ R q ∧ ¬ InRange b.jt 20 q ∧ ¬ InRange b.hjt 64 q) (hc : c = b.watch H Q)
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 frameSize c.Out NoH (lEntry L2 true) (PEntry C c x r true) g s (rtRel c.σ₀.own)) :
    At2 (b.hide H).k (b.hide H).m0 frameSize (b.hide H).Out NoH (lEntry L2 true) (PEntry C (b.hide H) x r true) g s (rtRel (b.hide H).σ₀.own) := by
  have hAb := bad_base K hc hA
  have he2 := K.hide he hL
  obtain ⟨σ, hn, ht⟩ := hA.p.rt
  obtain ⟨r', rfl, hr', hX, hh⟩ := rtNow_base K hc hn
  have hH : Held H r' s.data.dmem := held_of_same K (fun q hq hq' ↦ cut_same K he rfl rfl hAb hq hq') hr' hX.1 hh
  have ht := todo_base K hc ht
  have hp := hAb.p
  refine ⟨hAb.pc, hAb.fixed, hAb.wf, hAb.m, KeptOff.rel fun p hp hm ↦ hAb.kept.off p (fun hx ↦ hp (.inl hx)) hm,
    fun p hp ↦ hAb.frame p fun hx ↦ hp (hx.imp_right (Or.imp_right (Or.imp_left (Or.imp_left .inl)))), fun j a n hr hn i hi ho ↦ ?_, fun _ hr ↦ (by cases hr),
    ⟨⟨r'.hold H.hidden, rtNow_hide K hr' hH, ht.1, fun l hl ↦ ?_⟩, hp.df, hp.wptr, hp.wlen, hp.wcap, hp.prog, hp.len, hp.fpc, hp.lt, hp.status, hp.bytes⟩⟩
  · rcases ho with (ho | ho) | ho
    · exact hAb.outer j a n hr hn i hi (.inl ho)
    · -- a region of the cut is one of the entry's objects or a GOT slot
      have h6 : j < 6 := base_index (A := lEntry L2 true) rfl hr
      have hm := base_regions rfl rfl hAb h6 hr
      have hx : InRange a n (a + BitVec.ofNat 64 i) := inRange_offset hi
      have no : ∀ o ∈ (b.hide H).objs, ¬ InRange o.1 o.2 (a + BitVec.ofNat 64 i) := fun o ho' hx ↦ by
        obtain ⟨k, hk, e⟩ := range_offset hx
        exact he2.notOwn o ho' k hk (.inr (e ▸ ho))
      simp only [Ctx.baseRegions, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact no (b.base - BitVec.ofNat 64 b.S, b.S + frameSize + 8) (List.mem_cons_self ..) (stack_of_frame he (o := 0) (n := frameSize + 8) (by omega) (by rwa [BitVec.add_zero]))
      · exact no (b.inp, 192) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hx
      · exact no (b.outp, 32) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hx
      · exact K.got "free" (by decide) i hi ho.1
      · exact K.got "memcpy" (by decide) i hi ho.1
      · exact no (b.jt, 20) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) hx
    · exact hAb.outer j a n hr hn i hi (.inr ho)
  · obtain ⟨h1, h2, h3, h4⟩ := ht.2 l hl
    refine ⟨mem_hold.mpr ⟨h1, fun hL ↦ ?_⟩, fun i hi ↦ (h2 i hi).imp_left .inl, h3, h4⟩
    obtain ⟨-, -, h5⟩ := K.held.hid l hL
    obtain ⟨h6, h7⟩ := h5 0 h4
    exact (h2 0 h4).elim (K.held.own _ h6 h7) fun hx ↦ isNone_not_some hx (K.held.isSome h6 h7)

/-- A run's facts at the hidden runtime. -/
theorem runOk_hide (hr : RunOk PR b x r) : RunOk PR (b.hide H) x r :=
  ⟨hr.encodes, hr.mainFrame, hr.areas, hr.start, hr.pbytes, hr.prog, hr.pslot, hr.pok, hr.pbl, hr.witness, hr.wlen, hr.wcap, hr.wptrLt, hr.shape,
    fun l hl i hi ↦ (hr.fresh l hl i hi).imp_left .inl, hr.nodup⟩

/-- **`H` is held at the entry's return**: its bytes are none that the call writes. -/
theorem end_held (K : HoldEntry b H R) (hn : RtNow b σ d) (hX : H.LiveOk σ) (hh : ∀ q, H.F q → InHole q → (d.get? q).isNone)
    (hf : SameOutside b.m0.dmem d fun a ↦ OutRegion b.outp b.buf b.cap 1 a ∨ b.Stack a ∨ b.σ₀.own a ∨ Unm b.m0 a) : Held H σ d := by
  refine held_of_same K (fun q hq hq' ↦ hf q ?_) hn hX hh
  rintro ((h | h) | h | h | h)
  · refine K.objs.range (b := (b.outp, 32)) (by simp [Ctx.callObjs]) q hq ?_
    obtain ⟨i, hi, rfl⟩ := range_offset h
    rw [at', ProverAsm.Runtime.add_ofNat_add]
    exact inRange_offset (show 16 + i < 32 by omega)
  · exact K.objs.range (b := (b.buf, b.cap)) (by simp [Ctx.callObjs]) q hq (by simpa using h)
  · refine K.objs.range (b := (b.base - BitVec.ofNat 64 b.S, b.S + frameSize + 8)) (by simp [Ctx.callObjs]) q hq (stack_call.mpr ?_)
    exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  · exact K.held.own q hq hq' h
  · exact isNone_not_some h (K.held.isSome hq hq')

/-- **An end at the hidden runtime is one of the entry, with `H` held.** -/
theorem ended_hide (K : HoldEntry b H R) {st : MachineState} (h : Ended C (b.hide H) x st) : EndHeld C b H x st := by
  obtain ⟨hF, σ, hn⟩ := h
  obtain ⟨r', hr, hX, hh, hs⟩ := rtNow_unhide K hn
  rcases hF with ⟨h1, h2, h3, h4, h5, h6⟩ | h
  swap
  · exact ⟨.inr h, .inl h⟩
  have hf : SameOutside b.m0.dmem st.data.dmem fun a ↦ OutRegion b.outp b.buf b.cap 1 a ∨ b.Stack a ∨ b.σ₀.own a ∨ Unm b.m0 a := fun q hq ↦ by
    by_cases hx : H.hidden.F q
    · exact hs q hx
    · exact h6 q fun h ↦ hq (h.imp_right (Or.imp_right (Or.imp_left fun h ↦ h.resolve_right hx)))
  refine ⟨.inl ⟨h1, h2, ⟨h3.1, fun q hq hm ↦ ?_⟩, h4, h5, hf⟩, .inr ⟨h1, r', hr, end_held K hr hX hh hf⟩⟩
  by_cases hx : H.hidden.F q
  · rw [hs q hx]
    exact hm
  · exact h3.2 q (fun h ↦ h.elim hq hx) hm

/-- **From `start`'s return to `cpu::prove`'s call, or to the entry's end with `H` held.** `hL`: the held blocks are off the input's areas and the jump tables. -/
theorem started_return (hc : c = b.watch H Q) (he : EntryBase b x R) (K : HoldEntry b H R) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hL : ∀ q, InRegions H.L q → ¬ R q ∧ ¬ InRange b.jt 20 q ∧ ¬ InRange b.hjt 64 q) (hfree : FreeSpec b.rt b.S) (hdrop : ProgramDropSpec PR (b.hide H).rt b.S)
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 frameSize c.Out NoH started (QStarted PR c x) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! cpuProveLabel ∨ EndHeld C b H x st) s := by
  refine (started_ends hc he K hp (E := EndHeld C b H x)
    (fun hr hB ↦ (entry2_ended (K.hide he hL) (runOk_hide hr) hp (FreeSpec.hide hfree) hdrop (bad_hide K he hL hc hB)).mono fun _ ↦ ended_hide K) (fun h hn ↦ ⟨h, ?_⟩) hA).mono
    fun _ h ↦ h.imp_left fun h ↦ h.1.1
  obtain ⟨r', rfl, hr, hX, hh⟩ := rtNow_base K hc hn
  exact h.symm.imp_right fun ⟨h1, _, _, _, _, h6⟩ ↦ ⟨h1, r', hr, end_held K hr hX.1 hh h6⟩

end

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat} {M X : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr}

/-- **`ReturnKept` from the held set at the return**: `K` is the entry restarted after `start`'s call. -/
theorem Restarted.kept {PR : ProgramRepr} {σ' σ : RtState} {m1 m m' : MachineData} {L : List HeapBlock} {d : DataMem} (Z : Restarted PR b tb cell off x R M t σ' m1 m L d)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) (hX : ExtraAt X tb b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hn : RtNow (b.restart d (σ'.without L)) σ m'.dmem)
    (hH : Held ((sharedHold (σ'.without L) (sharedMem tb (withTables M d) t) d).with X) σ m'.dmem) : ∃ t', ReturnKept b tb cell off M X t' σ m' := by
  have hV := readyVocab_entry Z.image Z.ready Z.safe Z.mapped Z.step.apart Z.base.got hcw
  obtain ⟨hX1, hXs⟩ := hX.restart Z.step
  have hF : ∀ {q}, sharedMem tb (withTables M d) t q → ((sharedHold (σ'.without L) (sharedMem tb (withTables M d) t) d).with X).F q := fun hq ↦ .inl (.inr (.inr (.inl hq)))
  -- a held byte that is mapped at the restart: its value, and off the runtime
  have fact : ∀ {q}, ((sharedHold (σ'.without L) (sharedMem tb (withTables M d) t) d).with X).F q → (d.get? q).isSome →
      m'.dmem.get? q = d.get? q ∧ (m'.dmem.get? q).isSome ∧ ¬ σ.own q := fun hq hm ↦
    have e := hH.same _ hq
    ⟨e, e ▸ hm, hH.own _ hq (hole_isSome Z.hole hm)⟩
  have off_ : ∀ {q}, ((sharedHold (σ'.without L) (sharedMem tb (withTables M d) t) d).with X).F q → (∀ c ∈ (σ'.without L).live, ¬ InRange c.1 c.2 q) →
      ∀ c ∈ σ.live, ¬ InRange c.1 c.2 q := fun hq hno c hc hx ↦ by
    by_cases hl : c ∈ (sharedHold (σ'.without L) (sharedMem tb (withTables M d) t) d).L
    · exact hno c (mem_shared.mp hl).1 hx
    · obtain ⟨i, hi, rfl⟩ := range_offset hx
      exact hH.vis c hc hl i hi hq
  have Q : ∀ {Y : BitVec 64 → Prop}, (∀ q, Y q → sharedMem tb (withTables M d) t q) → Quiet (σ'.without L) σ d m'.dmem Y := fun {Y} hY ↦ {
    threads := hH.threads
    live := hn.2.1
    same := fun q hq ↦ hH.same q (hF (hY q hq))
    own := fun q hq ↦ hH.own q (hF (hY q hq)) (hole_isSome Z.hole ((readyVocab tb cell off (σ'.without L) { b.m0 with dmem := d }).Sh.off hV q (hY q hq)).1)
    keep := fun c hc ⟨q, hq, hx⟩ ↦ (hH.hid c ((mem_shared (d := d)).mpr ⟨hc, q, hY q hq, hx⟩)).1
    new := fun c hc ↦ by
      by_cases hl : c ∈ (sharedHold (σ'.without L) (sharedMem tb (withTables M d) t) d).L
      · exact .inl (mem_shared.mp hl).1
      · refine .inr fun ⟨q, hq, hx⟩ ↦ ?_
        obtain ⟨i, hi, rfl⟩ := range_offset hx
        exact hH.vis c hc hl i hi (hF (hY _ hq)) }
  have hgb : gPowBlocks m'.dmem = gPowBlocks d := gPowBlocks_same fun i hi ↦ hH.same _ (hF (.inl (.inr (written_stat (tables_written hi)))))
  have hM : withTables M m'.dmem = withTables M d := by
    funext q
    unfold withTables
    rw [hgb]
  have hr := Z.ready.toReadyState.step (Q (Y := fun q ↦ withTables M d q ∨ StatByte tb q) fun _ hq ↦ .inl hq) (fun _ ↦ Iff.rfl) hcw
  obtain ⟨t', ht, hte, -⟩ := tableShared.step (H := ProverX64V3Clmul.Hints.TableMem t)
    ⟨t, Z.ready.table, fun _ ↦ Iff.rfl, fun p hp ↦ (readyVocab tb cell off (σ'.without L) { b.m0 with dmem := d }).Sh.off hV p (.inr hp)⟩
    (Q fun _ hq ↦ .inr hq).threads hn.2.1 (Q fun _ hq ↦ .inr hq).same (Q fun _ hq ↦ .inr hq).own (Q fun _ hq ↦ .inr hq).keep (Q fun _ hq ↦ .inr hq).new
  have himage : ∀ r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb, ∀ q, InRange r.1 r.2 q →
      ((sharedHold (σ'.without L) (sharedMem tb (withTables M d) t) d).with X).F q ∧ (d.get? q).isSome ∧ ∀ c ∈ (σ'.without L).live, ¬ InRange c.1 c.2 q := fun r hr q hx ↦ by
    rcases List.mem_append.mp hr with hr' | hr'
    · obtain ⟨h1, h2⟩ := Z.image.held.held r hr'
      refine ⟨?_, BarFix.mapped h1 hx, (h2 q hx).2.1⟩
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact .inl (.inr (.inl ⟨r, hr', hx⟩))
      · exact hF (image_shared Z.image.loader.scratch hV ⟨r, List.mem_append_left _ hr', hx⟩)
    · obtain ⟨h1, h2⟩ := Z.image.held.cells r hr'
      exact ⟨hF (image_shared Z.image.loader.scratch hV ⟨r, List.mem_append_right _ hr', hx⟩), BarFix.mapped h1 hx, (h2 q hx).2.1⟩
  refine ⟨t', hn.1, hn.2.1, hn.2.2.1, ?_, ?_, ?_, fun q hq ↦ ?_, fun r hr ↦ ⟨fun i hi ↦ ?_, fun q hx ↦ ?_⟩, fun q ⟨r, hr, hx⟩ ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hM]
    exact { hr with table := ht, tableApart := fun p hp hx ↦ Z.ready.tableApart p hp ((hte p).2 hx) }
  · rw [hM]
    exact fun p hp ↦ ⟨(fact (hF (.inl (.inl hp))) (Z.mapped p hp)).2.2, (Z.safe p hp).2⟩
  · rw [hM]
    exact fun p hp ↦ (fact (hF (.inl (.inl hp))) (Z.mapped p hp)).2.1
  · exact hH.isNone (.inl (.inl hq)) hq
  · obtain ⟨h1, h2, -⟩ := himage r hr _ (inRange_offset hi)
    exact (fact h1 h2).2.1
  · obtain ⟨h1, h2, h3⟩ := himage r hr q hx
    exact ⟨(fact h1 h2).2.2, off_ h1 h3⟩
  · obtain ⟨h1, h2⟩ := himg.held.held r (List.mem_append_left _ hr)
    exact (hH.same q (.inl (.inr (.inl ⟨r, hr, hx⟩)))).trans
      (Z.step.same q (BarFix.mapped h1 hx) (h2 q hx).1 fun hw ↦ (writes_facts himg hw).2.2.2.1 ⟨r, hr, hx⟩)
  · obtain ⟨h1, h2, h3⟩ := fact (.inr hq) (hX1.mapped q hq)
    exact ⟨h1.trans (hXs q hq), h2, h3, off_ (.inr hq) (hX1.off q hq).2.1⟩

/-- **From Prove's entry to `cpu::prove`'s call, or to the return with an error of the input, with what the next call needs** (`ReturnKept`), or to a failed allocation. The premises are
those of `prove_to_cpu_prove_kept`, but for `hdrop`, which is for each runtime. -/
theorem prove_to_return {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {Sf : Nat} (he : EntryHyp b x R)
    (hX : ExtraAt X tb b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0) (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hh : HoleUnmapped b.m0.dmem) (hr : ReadyCall b.σ₀ tb cell off M t b.m0.dmem) (hs : MemSafe proveImageAll b.σ₀ M) (hm : ∀ p, M p → (b.m0.dmem.get? p).isSome)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) (hR : ∀ p, R p → ¬ InHole p)
    (hcall : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hstart : StartSpecK PR b.rt b.S (InRegions (startWrites tb)) tb) (hpath : addrOf hrkPathError ≠ 0) (hkeys : ∀ p, M p → ¬ InRange (keysCell tb) 24 p)
    (hRm : ∀ p, R p → (b.m0.dmem.get? p).isSome) (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8)) (hfree : FreeSpec b.rt b.S)
    (hfree' : FreeSpec b.rt Sf) (hdrop : ∀ rt, FreeSpec rt Sf → ProgramDropSpec PR rt b.S) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! cpuProveLabel ∨ AtAllocFailure st ∨
      (st.pc = retOf b.m0 ∧ FinalK C b tb x st ∧ ∃ σ t', ReturnKept b tb cell off M X t' σ st.data)) ⟨b.m0, Host.addrOf b.k⟩ := by
  have he' := he.toEntryBase
  have hla := he.rt.2.2.1
  refine (entry_started he himg hp hstart hpath hh hr.random hstk fun q hq hx ↦
    hcall q (.inl (.inl (.inl (hr.tablesMem q hq)))) (.inr (.inl hx))).bind fun st h ↦ ?_
  rcases h with ⟨g, m1, hat, hk1, hA⟩ | h
  swap
  · exact .done _ (.inr (.inl h))
  obtain ⟨-, -, -, σ', hpost, hsp, hlv⟩ := id hA.p
  obtain ⟨L, d, Z⟩ := restarted he' himg hh hr hs hm hcw hcall hkeys hRm hla hat hk1 hpost hsp hlv
  have hV := readyVocab_entry Z.image Z.ready Z.safe Z.mapped Z.step.apart Z.base.got hcw
  have K0 : HoldEntry (b.restart d (σ'.without L)) _ R := sharedHold_entry Z.image hV Z.hole Z.base Z.step.apart hR Z.apart
  have hX1 : ExtraAt X tb (b.restart d (σ'.without L)).σ₀ (frameSize + (b.restart d (σ'.without L)).S) 1 R (b.restart d (σ'.without L)).buf (b.restart d (σ'.without L)).cap
      (b.restart d (σ'.without L)).m0 := (hX.restart Z.step).1
  have K := hX1.entry Z.base Z.hole K0
  have hcut := Z.at_.cut (Q := fun _ ↦ True) he' himg hla hh hA Z.post K trivial
  -- a held block is off the input's areas and the jump tables
  have hL : ∀ q, InRegions (sharedHold (σ'.without L) (sharedMem tb (withTables M d) t) d).L q → ¬ R q ∧ ¬ InRange b.jt 20 q ∧ ¬ InRange b.hjt 64 q := fun q ⟨c, hc, hx⟩ ↦ by
    obtain ⟨hc, hm⟩ := mem_shared.mp hc
    have ro : ∀ r ∈ proveImageAll.fixed, ¬ InRange r.1 r.2 q := fun r hr hy ↦ ((Z.image.held.held r (List.mem_append_left _ hr)).2 q hy).2.1 c hc hx
    refine ⟨fun hq ↦ Z.apart q (.inr ⟨c, hc, hm, hx⟩) (.inl hq), ?_, ro _ (startRo_fixed (b.hjt, 64) (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))⟩
    obtain ⟨j, hj, e⟩ := List.mem_map.mp entry_jump
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have h := ro _ (jump_fixed hj)
    rw [e1, e2] at h
    exact h
  refine (started_return (C := C) rfl Z.base K hp hL hfree (hdrop _ (FreeSpec.hide hfree')) (at_watch hcut rfl hcut.p.hole (hcut.p.watch K))).mono fun st' h ↦ ?_
  rcases h with h | ⟨hF, h | ⟨hpc, σ, hn, hH⟩⟩
  · exact .inl h
  · exact .inr (.inl h)
  · have hF := Z.at_.final he' hla hF
    rcases id hF with ⟨h1, -⟩ | h
    · obtain ⟨t', h⟩ := Z.kept hcw hX himg hn hH
      exact .inr (.inr ⟨h1, hF, σ, t', h⟩)
    · exact .inr (.inl h)

end

end

#guard_axioms started_return
#guard_axioms prove_to_return

end ProverAsm.Contract.Prove
