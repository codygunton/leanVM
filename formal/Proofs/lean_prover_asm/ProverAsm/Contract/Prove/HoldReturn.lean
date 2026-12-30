module

public import ProverAsm.Contract.Prove.HoldStarted
import ProverAsm.Heavy

/-!
# What Prove's return with an error of the input leaves for the next call

`FinalK` says of a return before `cpu::prove`'s call what the caller of one call needs: the status, the output and the frame. It names no state of the runtime, so nothing of the ready state.
Here the same walk keeps it:

- `Runtime.track`: the runtime in whose view a block that was given back is the runtime's own. At the entry's return the runtime owns only what it owned at the entry or what was unmapped there, so
  the blocks that the caller had are live still. The caller's blocks cannot be held blocks: the input's areas and the output's buffer can be in them;
- `HoldSet.hidden`, `Ctx.hide`: the entry whose runtime hides the held blocks. The second drop loop gives blocks back, so the runtime that watches `H.LiveOk` has no contract of `free` for
  each block; this one has (`FreeSpec.hide`). The bytes that the image fixes are not in it, since the entry reads its jump tables there;
- `started_return`: from `start`'s return to `cpu::prove`'s call, or to the entry's return with `H` held (`EndHeld`);
- `Restarted.at_call`: what the arrival at `cpu::prove`'s call from the restarted entry says of the call's own entry;
- **`prove_to_return`**: from Prove's entry to `cpu::prove`'s call, with its facts, or to a return with `ReturnKept`, or to a stop of `start`.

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

/-- The bytes of the blocks of `L` that are not live at `σ`. -/
def Gone (L : List HeapBlock) (σ : RtState) (q : BitVec 64) : Prop := ∃ l ∈ L, l ∉ σ.live ∧ InRange l.1 l.2 q

/-- The runtime's state `σ` that also owns the blocks of `L` that are not live. -/
def _root_.ProverAsm.Runtime.RtState.track (σ : RtState) (L : List HeapBlock) : RtState := { σ with own := fun q ↦ σ.own q ∨ Gone L σ q }

set_option linter.dupNamespace false in
/-- **The runtime `rt` that owns each block of `L` from the time it is given back.** -/
def _root_.ProverAsm.Runtime.Runtime.track (rt : Runtime) (L : List HeapBlock) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := rt.pre
  Inv σ d := ∃ r : RtState, σ = r.track L ∧ rt.Inv r d
  inv_frame := by
    rintro _ d d' ⟨r, rfl, h⟩ hd
    exact ⟨r, rfl, rt.inv_frame r d d' h fun p hp ↦ hd p (.inl hp)⟩
  inv_rec := by
    rintro _ d ⟨r, rfl, h⟩ i hi ht
    obtain ⟨h1, v, h2, h3, h4⟩ := rt.inv_rec r d h i hi ht
    exact ⟨fun q hq ↦ .inl (h1 q hq), v, h2, h3, fun hv ↦ ⟨fun q hq ↦ .inl ((h4 hv).1 q hq), (h4 hv).2⟩⟩
  inv_tls := by
    rintro _ _ d ⟨r, rfl, h⟩ ⟨r', rfl, h'⟩
    exact rt.inv_tls r r' d h h'

/-- The held bytes of the hole and of the hidden blocks of `H`. -/
def _root_.ProverAsm.Runtime.HoldSet.hidden (H : HoldSet) : HoldSet := { H with F := fun q ↦ H.F q ∧ (InHole q ∨ InRegions H.L q) }

/-- No live block has a held byte. -/
def NoMeet (H : HoldSet) (σ : RtState) : Prop := ∀ l ∈ σ.live, ∀ i < l.2, ¬ H.F (l.1 + BitVec.ofNat 64 i)

/-- **The entry `b` with the runtime that owns the hidden blocks of `H`**, shows no block with a held byte and none that is neither the entry's nor new, and owns each other block of the entry
from the time it is given back. -/
def _root_.ProverX64V3Clmul.Shim.Ctx.hide (b : ProverX64V3Clmul.Shim.Ctx) (H : HoldSet) : ProverX64V3Clmul.Shim.Ctx :=
  { b with rt := ((b.rt.hold H.hidden).watch fun σ ↦ NoMeet H σ ∧ NewOrOld b σ.live).track (b.σ₀.hold H.hidden).live, σ₀ := b.σ₀.hold H.hidden }

/-- **The entry's return with `H` held**, with the runtime at some state, the live blocks the entry's, each live still. -/
def EndHeld [Host] {Trace Block : Type} (C : Callees (EntryTypes Trace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (H : HoldSet) (x : Input) (st : MachineState) : Prop :=
  EntryReturn C b x st ∧ ∃ r, RtNow b r st.data.dmem ∧ Held H r st.data.dmem ∧ (∀ c ∈ b.σ₀.live, c ∈ r.live) ∧ ∀ c ∈ r.live, c ∈ b.σ₀.live

/-- **What a return of Prove before `cpu::prove`'s call leaves in the process**, at the state `m` with the runtime at `σ`, for a call from `b` with the ready state's memory `M`:

- `inv`, `live`, `got`: the runtime (`RtAt`);
- `fresh`: the runtime owns only what it owned at the entry or what was unmapped there, so none of the caller's other memory;
- `blocks`, `new`: the blocks that were live at the entry are live still, and each byte of another live block was the runtime's or unmapped there, so none is on the caller's stack or in
  its other memory;
- `named`: such another block is a buffer of `TABLES`, and there is none if `TABLES` was built at the entry (its `Once` word `0`);
- `callers`: such a block with a byte of the call's own objects, so each block of the caller's that holds a part of the input or the output's buffer, has no byte of the ready state's memory
  nor of `TABLE`;
- `ready`, `safe`, `mapped`, `hole`: the ready state with `M` and the buffers of `TABLES` that are there, and with `TABLE`, whose bytes `t` names;
- `image`, `fixed`: the image and the dispatcher's thread-locals are mapped and off the runtime and the heap; the image's fixed bytes are as at the entry;
- `extra`: more bytes `X` of the program, which are so at the entry, are as there and off the runtime and the heap. -/
structure ReturnKept [Kraken.Labels] (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off : Nat) (R M X : BitVec 64 → Prop) (t : Option ProverX64V3Clmul.Hints.GPowHdr) (σ : RtState)
    (m : MachineData) : Prop where
  inv : b.rt.Inv σ m.dmem
  live : LiveApart σ m.dmem
  got : GotSlots σ m.dmem
  fresh : ∀ q, σ.own q → b.σ₀.own q ∨ (b.m0.dmem.get? q).isNone
  blocks : ∀ c ∈ b.σ₀.live, c ∈ σ.live
  new : ∀ c ∈ σ.live, c ∈ b.σ₀.live ∨ ∀ q, InRange c.1 c.2 q → b.σ₀.own q ∨ (b.m0.dmem.get? q).isNone
  named : (∀ c ∈ σ.live, c ∈ b.σ₀.live ∨ c ∈ gPowBlocks m.dmem) ∧
    (gPowBlocks m.dmem = gPowBlocks b.m0.dmem ∨ gPowBlocks b.m0.dmem = [] ∧ ∀ c ∈ gPowBlocks m.dmem, c ∉ b.σ₀.live)
  callers : ∀ c ∈ b.σ₀.live, (∃ q, InRange c.1 c.2 q ∧ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q) →
    ¬ Meets (fun p ↦ withTables M m.dmem p ∨ ProverX64V3Clmul.Hints.TableMem t p) c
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
variable [Kraken.Labels] {σ : RtState} {d : DataMem} {L : List HeapBlock}

/-- If all of `L` is live, nothing is added. -/
theorem track_self (h : ∀ l ∈ L, l ∈ σ.live) : σ.track L = σ := by
  have e : (fun q ↦ σ.own q ∨ Gone L σ q) = σ.own := funext fun q ↦ propext ⟨fun hx ↦ hx.elim id fun ⟨l, hl, hn, _⟩ ↦ (hn (h l hl)).elim, .inl⟩
  unfold RtState.track
  rw [e]

theorem liveApart_untrack (h : LiveApart (σ.track L) d) : LiveApart σ d := ⟨fun c hc i hi ho ↦ h.1 c hc i hi (.inl ho), h.2⟩

theorem gotSlots_untrack (h : GotSlots (σ.track L) d) : GotSlots σ d := ⟨fun l hl ↦ ⟨(h.1 l hl).1, (h.1 l hl).2.1, fun i hi ho ↦ (h.1 l hl).2.2 i hi (.inl ho)⟩, h.2⟩

/-- The live blocks are pairwise different: each has a byte. -/
theorem liveApart_nodup (h : LiveApart σ d) : σ.live.Nodup :=
  h.2.1.imp_of_mem fun {c c'} hc _ ha e ↦ by
    subst e
    obtain ⟨-, hw, -, -, h0, -⟩ := h.2.2 c hc
    exact Fragment.not_apart hw hw (inRange_offset h0) (inRange_offset h0) ha

end

section
variable [Host] {rt : Runtime} {H : HoldSet} {S : Nat}

/-- **A call's post in the view that tracks `L`**: the blocks that are given back in the call are in what the caller gives (`hd`). -/
theorem rtPostRel_track {L : List HeapBlock} {r r' : RtState} {G Rel : BitVec 64 → Prop} {m m' : MachineData} (h : RtPostRel rt S r r' G Rel m m') (hd : ∀ q, Gone L r' q → Gone L r q ∨ G q)
    (hl : ∀ c ∈ r'.live, ∀ i < c.2, ¬ Gone L r' (c.1 + BitVec.ofNat 64 i)) (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ Gone L r' (gotAddr l + BitVec.ofNat 64 i)) :
    RtPostRel (rt.track L) S (r.track L) (r'.track L) G Rel m m' := by
  obtain ⟨⟨h1, h2⟩, h3, ⟨a1, a2⟩, h7, h8, ⟨g1, g2⟩, h12⟩ := h
  exact ⟨⟨h1, fun q hq ↦ h2 q fun hx ↦ hq (hx.imp_left .inl)⟩, ⟨r', rfl, h3⟩, ⟨fun c hc i hi hx ↦ hx.elim (a1 c hc i hi) (hl c hc i hi), a2⟩,
    fun q hq ↦ h7 q fun hx ↦ hq (hx.imp_left .inl), fun q hx ↦ hx.elim (fun hx ↦ (h8 q hx).imp_left .inl) fun hx ↦ (hd q hx).elim (fun h ↦ .inl (.inr h)) fun h ↦ .inr (.inr h),
    ⟨fun l hs ↦ ⟨(g1 l hs).1, (g1 l hs).2.1, fun i hi hx ↦ hx.elim ((g1 l hs).2.2 i hi) (hg l hs i hi)⟩, g2⟩, h12⟩

/-- **`free` at the runtime that tracks `L`**: a block of `L` that is given back is the runtime's own then. -/
theorem _root_.ProverAsm.Runtime.FreeSpec.track (h : FreeSpec rt S) (L : List HeapBlock) : FreeSpec (rt.track L) S := by
  rintro _ n m ⟨⟨⟨a1, ⟨r, rfl, a2⟩, a3, a4, a5, a6⟩, hb⟩, h1⟩
  refine (h r n m ⟨⟨⟨a1, a2, liveApart_untrack a3, fun p hp ho ↦ a4 p hp (.inl ho), gotSlots_untrack a5, a6⟩, hb⟩, h1⟩).mono fun _ ⟨a, b, ⟨σ', hA, hh⟩, c⟩ ↦ ⟨a, b, ⟨σ'.track L, ?_, hh⟩, c⟩
  rcases hA with ⟨e, hA, hl⟩ | ⟨e, hA, hl⟩
  · have g : ∀ q, Gone L σ' q → Gone L r q := fun q ⟨l, h1, h2, h3⟩ ↦ ⟨l, h1, hl ▸ h2, h3⟩
    exact .inl ⟨e, rtPostRel_track hA (fun q h ↦ .inl (g q h)) (fun c hc i hi h ↦ a3.1 c (hl ▸ hc) i hi (.inr (g _ h))) fun l hs i hi h ↦ (a5.1 l hs).2.2 i hi (.inr (g _ h)), hl⟩
  · have hn := (hb.resolve_left e).1
    have g : ∀ q, Gone L σ' q → Gone L r q ∨ InRange (reg m .rdi) n q := fun q ⟨l, h1, h2, h3⟩ ↦ by
      by_cases hx : l = (reg m .rdi, n)
      · subst hx
        exact .inr h3
      · exact .inl ⟨l, h1, fun hi ↦ h2 (by rw [hl]; exact (List.mem_erase_of_ne hx).2 hi), h3⟩
    refine .inr ⟨e, rtPostRel_track hA g (fun c hc i hi h ↦ ?_) (fun l hs i hi h ↦ ?_), hl⟩
    · rw [hl] at hc
      obtain ⟨hne, hc⟩ := (List.Nodup.mem_erase_iff (liveApart_nodup (liveApart_untrack a3))).1 hc
      exact (g _ h).elim (fun h ↦ a3.1 c hc i hi (.inr h)) fun h ↦ hne (liveApart_eq a3 hc hn (inRange_offset hi) h)
    · exact (g _ h).elim (fun h ↦ (a5.1 l hs).2.2 i hi (.inr h)) fun h ↦ a5.2.1 _ hn l hs i hi h

/-- `free` at a runtime whose states meet `X`, if `X` stays when blocks are given back. -/
theorem _root_.ProverAsm.Runtime.FreeSpec.watch {X : RtState → Prop} (h : FreeSpec rt S) (hX : ∀ σ σ' : RtState, σ'.live ⊆ σ.live → X σ → X σ') : FreeSpec (rt.watch X) S :=
  fun σ n m ⟨⟨hp, hb⟩, h1⟩ ↦ by
    obtain ⟨hp, hx⟩ := rtPre_watch.1 hp
    refine (h σ n m ⟨⟨hp, hb⟩, h1⟩).mono fun _ ⟨a, b, ⟨σ', hA, hh⟩, c⟩ ↦ ⟨a, b, ⟨σ', ?_, hh⟩, c⟩
    rcases hA with ⟨e, hA, hl⟩ | ⟨e, hA, hl⟩
    · exact .inl ⟨e, rtPostRel_watch.2 ⟨hA, hX _ _ (fun _ h ↦ hl ▸ h) hx⟩, hl⟩
    · exact .inr ⟨e, rtPostRel_watch.2 ⟨hA, hX _ _ (by rw [hl]; exact List.erase_subset) hx⟩, hl⟩

theorem _root_.ProverAsm.Runtime.FreeSpec.hide {b : ProverX64V3Clmul.Shim.Ctx} (h : FreeSpec b.rt S) : FreeSpec (b.hide H).rt S :=
  (h.hold.watch fun _ _ hs hx ↦ ⟨fun l hl ↦ hx.1 l (hs hl), fun l hl ↦ hx.2 l (hs hl)⟩).track _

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

theorem rtNow_hide (K : HoldEntry b H R) (hn : RtNow b σ d) (hH : Held H σ d) (hb : ∀ c ∈ b.σ₀.live, c ∈ σ.live) (hnew : NewOrOld b σ.live) : RtNow (b.hide H) (σ.hold H.hidden) d :=
  ⟨⟨σ.hold H.hidden, (track_self fun _ hl ↦ mem_hold.mpr ⟨hb _ (mem_hold.mp hl).1, (mem_hold.mp hl).2⟩).symm, ⟨σ, rfl, hn.1, hH.hidden⟩,
      fun l hl ↦ hH.vis l (mem_hold.mp hl).1 (mem_hold.mp hl).2, fun l hl ↦ hnew l (mem_hold.mp hl).1⟩, liveApart_hold hn.2.1 hH.hidden,
    gotSlots_hold hn.2.2.1 fun l hl i hi hq ↦ K.got l hl i hi hq.1, fun a ho ↦ ho.elim (fun ho ↦ (hn.2.2.2 a ho).imp_left .inl) fun ho ↦ .inl (.inr ho)⟩

/-- **From the hidden runtime back**, with the entry's live blocks live still: a byte of one that was given back would be the runtime's, and such a byte was the runtime's at the entry or unmapped. -/
theorem rtNow_unhide (K : HoldEntry b H R) (hla : LiveApart b.σ₀ b.m0.dmem) (h : RtNow (b.hide H) σ d) : ∃ r, RtNow b r d ∧ H.LiveOk r ∧ (∀ q, H.F q → InHole q → (d.get? q).isNone) ∧
    (∀ q, H.hidden.F q → d.get? q = b.m0.dmem.get? q) ∧ (∀ c ∈ b.σ₀.live, c ∈ r.live) ∧ NewOrOld b r.live ∧ ∀ c ∈ r.live, c ∈ b.σ₀.live ∨ c ∈ σ.live := by
  obtain ⟨⟨_, rfl, ⟨r, rfl, h1, hH⟩, hX, hnew⟩, h2, h5, h8⟩ := h
  refine ⟨r, ⟨h1, liveApart_unhold (liveApart_untrack h2) hH, (gotSlots_unhold (gotSlots_untrack h5) hH).1, fun a ho ↦ ?_⟩,
    ⟨fun l hl ↦ (hH.hid l hl).1, fun l hl hL ↦ hX l (mem_hold.mpr ⟨hl, hL⟩), hH.threads⟩,
    fun q hq hh ↦ hH.isNone ⟨hq, .inl hh⟩ hh, fun q hq ↦ (hH.same q hq).trans (congrArg (·.get? q) K.mem), fun c hc ↦ ?_,
    fun c hc ↦ (Classical.em (c ∈ H.L)).elim (fun hL ↦ .inl (K.held.hid c hL).1) fun hL ↦ hnew c (mem_hold.mpr ⟨hc, hL⟩),
    fun c hc ↦ (Classical.em (c ∈ H.L)).elim (fun hL ↦ .inl (K.held.hid c hL).1) fun hL ↦ .inr (mem_hold.mpr ⟨hc, hL⟩)⟩
  · rcases h8 a (.inl (.inl ho)) with (hx | hx) | hx
    · exact .inl hx
    · by_cases hh : InHole a
      · exact .inr (K.held.isNone hx.1 hh)
      · exact (hH.own a hx hh ho).elim
    · exact .inr hx
  · by_cases hL : c ∈ H.L
    · exact (hH.hid c hL).1
    refine Classical.byContradiction fun hn ↦ ?_
    obtain ⟨hm, -, -, -, h0, -⟩ := hla.2.2 c hc
    have ho := h8 (c.1 + BitVec.ofNat 64 0) (.inr ⟨c, mem_hold.mpr ⟨hc, hL⟩, fun hx ↦ hn (mem_hold.mp hx).1, inRange_offset h0⟩)
    rcases ho with (ho | ho) | ho
    · exact hla.1 c hc 0 h0 ho
    · exact K.held.vis c hc hL 0 h0 ho.1
    · exact isNone_not_some ho (hm 0 h0)

/-- **The second drop loop's entry at the hidden runtime**, from the watched one. `hO`: each live block is the entry's or one of `L`, which the loop gives back (`hr`); so each other
live block there is the entry's. -/
theorem bad_hide {L : List HeapBlock} (K : HoldEntry b H R) (he : EntryBase b x R) (hL : ∀ q, InRegions H.L q → ¬ R q ∧ ¬ InRange b.jt 20 q ∧ ¬ InRange b.hjt 64 q) (hc : c = b.watch H Q)
    (hQ : ∀ l, Q l → (∀ c ∈ b.σ₀.live, c ∈ l) ∧ NewOrOld b l) (hO : ∀ l, Q l → ∀ c ∈ l, c ∈ b.σ₀.live ∨ c ∈ L) (hr : ∀ c ∈ L, c ∈ r.elems 0 ++ r.wb ++ r.bl)
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 frameSize c.Out NoH (lEntry L2 true) (PEntry C c x r.any true) g s (rtRel c.σ₀.own)) :
    At2 (b.hide H).k (b.hide H).m0 frameSize (b.hide H).Out NoH (lEntry L2 true) (PEntry C (b.hide H) x { r with only := (· ∈ b.σ₀.live) } true) g s (rtRel (b.hide H).σ₀.own) := by
  have hAb := bad_base K hc hA
  have he2 := K.hide he hL
  obtain ⟨σ, hn, ht, -⟩ := hA.p.rt
  obtain ⟨r', rfl, hr', hX, hh⟩ := rtNow_base K hc hn
  have hH : Held H r' s.data.dmem := held_of_same K (fun q hq hq' ↦ cut_same K he rfl rfl hAb hq hq') hr' hX.1 hh
  have ht := todo_base K hc ht
  have hp := hAb.p
  refine ⟨hAb.pc, hAb.fixed, hAb.wf, hAb.m, KeptOff.rel fun p hp hm ↦ hAb.kept.off p (fun hx ↦ hp (.inl hx)) hm,
    fun p hp ↦ hAb.frame p fun hx ↦ hp (hx.imp_right (Or.imp_right (Or.imp_left (Or.imp_left .inl)))), fun j a n hr hn i hi ho ↦ ?_, fun _ hr ↦ (by cases hr),
    ⟨⟨r'.hold H.hidden, rtNow_hide K hr' hH (hQ _ hX.2).1 (hQ _ hX.2).2, ⟨ht.1, fun l hl ↦ ?_⟩, fun l hl ↦ ((hO _ hX.2 l (mem_hold.mp hl).1).imp_right (hr l)).symm⟩,
      hp.df, hp.wptr, hp.wlen, hp.wcap, hp.prog, hp.len, hp.fpc, hp.lt, hp.status, hp.bytes⟩⟩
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
theorem ended_hide (K : HoldEntry b H R) (hla : LiveApart b.σ₀ b.m0.dmem) {st : MachineState}
    (h : EndedIn C (b.hide H) x { r with only := (· ∈ b.σ₀.live) } st) : EndHeld C b H x st := by
  obtain ⟨hF, ⟨σ, hn, hO⟩, -⟩ := h
  obtain ⟨r', hr, hX, hh, hs, hb, -, hl⟩ := rtNow_unhide K hla hn
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF
  have hf : SameOutside b.m0.dmem st.data.dmem fun a ↦ OutRegion b.outp b.buf b.cap 1 a ∨ b.Stack a ∨ b.σ₀.own a ∨ Unm b.m0 a := fun q hq ↦ by
    by_cases hx : H.hidden.F q
    · exact hs q hx
    · exact h6 q fun h ↦ hq (h.imp_right (Or.imp_right (Or.imp_left fun h ↦ h.resolve_right hx)))
  refine ⟨⟨h1, h2, ⟨h3.1, fun q hq hm ↦ ?_⟩, h4, h5, hf⟩, r', hr, end_held K hr hX hh hf, hb, fun c hc ↦ (hl c hc).elim id (hO c)⟩
  by_cases hx : H.hidden.F q
  · rw [hs q hx]
    exact hm
  · exact h3.2 q (fun h ↦ h.elim hq hx) hm

/-- **From `start`'s return to `cpu::prove`'s call, or to the entry's end with `H` held.** `hL`: the held blocks are off the input's areas and the jump tables.
`hQ`: at `start`'s return the entry's live blocks are live, and the others are new. `hO`, `hLs`: they are
the blocks `L` that `start` returned, none if it refused the input. So at the entry's end no block but the entry's is live. -/
theorem started_return {L : List HeapBlock} (hc : c = b.watch H Q) (he : EntryBase b x R) (K : HoldEntry b H R) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hL : ∀ q, InRegions H.L q → ¬ R q ∧ ¬ InRange b.jt 20 q ∧ ¬ InRange b.hjt 64 q) (hla : LiveApart b.σ₀ b.m0.dmem) (hQ : ∀ l, Q l → (∀ c ∈ b.σ₀.live, c ∈ l) ∧ NewOrOld b l)
    (hO : ∀ l, Q l → ∀ c ∈ l, c ∈ b.σ₀.live ∨ c ∈ L) (hfree : FreeSpec b.rt b.S) (hdrop : ProgramDropTo PR (b.hide H).rt b.S (· ∈ b.σ₀.live))
    {g : Nat → BitVec 64} {s : MachineState} (hLs : ∀ a ∈ L, fieldOf s.data.dmem c.res 0 ≠ 2 ^ 64 - 1 ∧ a ∈ startBlocks s.data.dmem c.res)
    (hA : At2 c.k c.m0 frameSize c.Out NoH started (QStarted PR c x) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (fun st ↦ (AtCpuProve H Q PR b x st ∧ fieldOf s.data.dmem c.res 0 ≠ 2 ^ 64 - 1) ∨ EndHeld C b H x st) s := by
  refine started_ends hc he K hp (E := EndHeld C b H x) (fun hr hl hB ↦ (entry2_in (K.hide he hL) ((runOk_hide hr).only _) hp (FreeSpec.hide hfree) hdrop
    (bad_hide K he hL hc hQ hO (fun c h ↦ hl c (hLs c h).2) hB)).mono fun _ ↦ ended_hide K hla) (fun h0 h hn ↦ ⟨h, ?_⟩) hA
  obtain ⟨r', rfl, hr, hX, hh⟩ := rtNow_base K hc hn
  exact ⟨r', hr, end_held K hr hX.1 hh h.2.2.2.2.2, (hQ _ hX.2).1, fun c hc ↦ (hO _ hX.2 c hc).resolve_right fun h ↦ (hLs c h).1 h0⟩

end

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat} {M X : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr}

/-- **What the arrival at `cpu::prove`'s call from the restarted entry says of the call's own entry**: the program, the shared memory with the ready state as that entry left it, `TABLES` built,
the places of the arguments, and the bytes `X`. -/
theorem Restarted.at_call {PR : ProgramRepr} {σ' : RtState} {m1 m : MachineData} {L : List HeapBlock} {d : DataMem} {Q : List HeapBlock → Prop} {st : MachineState}
    (Z : Restarted PR b tb cell off x R M t σ' m1 m L d) (he : EntryBase b x R) (hcw : cell = tb + addrOf workerIdDtpoffLabel)
    (hX : ExtraAt X tb b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0) (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hR : ∀ p, R p → ¬ InHole p) (hQ : ∀ l, Q l → OffFrame b l) (h0 : fieldOf m.dmem b.res 0 ≠ 2 ^ 64 - 1)
    (h : AtCpuProve ((sharedHold (σ'.without L) (sharedMem tb (withTables M d) t) d).with X) Q PR (b.restart d (σ'.without L)) x st) :
    ∃ σ program bl, StartProgram x program ∧ CpuProvePreGot PR b.rt b.S σ x program bl x.rho st.data ∧
      SharedCall PR tb cell off b.σ₀ b.m0 (sharedMem tb (withTables M st.data.dmem) t) b.S σ program bl st.data ∧ ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧
      OffFrame b σ.live ∧ AtSlots b st.data ∧ ProgramApart bl st.data ∧ ExtraKept X b.m0.dmem b.S σ st.data := by
  obtain ⟨-, -, σ, program, bl, h1, h2, hq, hsl, hpa, -⟩ := h
  have hoff := hQ _ hq
  have hV := readyVocab_entry Z.image Z.ready Z.safe Z.mapped Z.step.apart Z.base.got hcw
  have K0 : HoldEntry (b.restart d (σ'.without L)) _ R := sharedHold_entry Z.image hV Z.hole Z.base Z.step.apart hR Z.apart
  obtain ⟨hX1, hXs⟩ := hX.restart Z.step
  have hX1 : ExtraAt X tb (b.restart d (σ'.without L)).σ₀ (frameSize + (b.restart d (σ'.without L)).S) 1 R (b.restart d (σ'.without L)).buf (b.restart d (σ'.without L)).cap
      (b.restart d (σ'.without L)).m0 := hX1
  obtain ⟨h2, hXk⟩ := hX1.call Z.hole K0 h2
  have hSC := sharedCall_of_held Z.image hV Z.hole (fun q hq ↦ shared_fixed Z.image Z.safe Z.ready.table hq) h2
    fun _ hq ↦ Ctx.OffStack.call he hoff hsl.rsp hsl.res hsl.prog hsl.pub hq
  -- `TABLES` at the call
  have hTs : ∀ i < 56, st.data.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi ↦
    h2.2.1.same _ (.inr (.inr (.inl (.inl (.inr (written_stat (tables_written hi)))))))
  have ht : ThreadsStep b.σ₀ (σ'.without L) b.m0 { b.m0 with dmem := d } := by
    refine ⟨congrFun Z.step.threads.1 0, fun hu ↦ ⟨Z.step.threads, fun hu' ↦ hu ?_⟩⟩
    refine ProverAsm.Runtime.WordAt.of_agree hu' fun i hi ↦ ?_
    have hx : InRange (addrOf poolLabel) 16 (addrOf poolLabel + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) := by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact inRange_offset (by omega)
    obtain ⟨⟨h1, h2, -⟩, -⟩ := writable_facts himg (stat_image
      (stat_ready (l := (poolLabel, 16)) (by decide +kernel) hx))
    exact (Z.step.same _ h1 h2 (off_written himg (a := .static (poolLabel, 16)) (by decide +kernel)
      (by decide +kernel) hx)).symm
  have hM' : withTables M st.data.dmem = withTables M d := by
    funext q
    unfold withTables
    rw [gPowBlocks_same hTs]
  refine ⟨σ, program, bl, h1, h2.1, ?_, ?_, hoff, ⟨hsl.ret, hsl.rsp, hsl.res, hsl.prog, hsl.pub⟩, hpa, { hXk with same := fun q hq ↦ (hXk.same q hq).trans (hXs q hq) }⟩
  · rw [hM']
    exact { hSC with shared := ⟨ready_since hSC.shared.1 ht, hSC.shared.2⟩ }
  · refine (Z.at_.leaves.2.2.2.1 h0).1.of_agree fun i hi ↦ ?_
    have e : addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i = addrOf gPowTablesLabel + BitVec.ofNat 64 (48 + i) := by
      rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
    show st.data.dmem.get? (addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i) = m.dmem.get? (addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i)
    rw [e]
    exact (hTs _ (by omega)).trans (Z.tables _ (by omega))

/-- **`ReturnKept` from the held set at the return**: `K` is the entry restarted after `start`'s call. -/
theorem Restarted.kept {PR : ProgramRepr} {σ' σ : RtState} {m1 m m' : MachineData} {L : List HeapBlock} {d : DataMem} (Z : Restarted PR b tb cell off x R M t σ' m1 m L d)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) (hX : ExtraAt X tb b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hn : RtNow (b.restart d (σ'.without L)) σ m'.dmem)
    (hH : Held ((sharedHold (σ'.without L) (sharedMem tb (withTables M d) t) d).with X) σ m'.dmem) (hb : ∀ c ∈ (σ'.without L).live, c ∈ σ.live) (hnew : ∀ c ∈ σ.live, c ∈ (σ'.without L).live) :
    ∃ t', ReturnKept b tb cell off R M X t' σ m' := by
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
  have fresh : ∀ q, (b.restart d (σ'.without L)).Fresh q → b.σ₀.own q ∨ (b.m0.dmem.get? q).isNone := fun q ho ↦ Classical.byContradiction fun hx ↦ by
    obtain ⟨h1, h2⟩ := not_or.1 hx
    obtain ⟨h3, h4⟩ := Z.step.keep q (by simpa using h2) h1
    exact ho.elim h4 fun h ↦ isNone_not_some h h3
  refine ⟨t', hn.1, hn.2.1, hn.2.2.1, fun q ho ↦ fresh q (hn.2.2.2 q ho), fun c hc ↦ hb c (Z.step.live c hc), fun c hc ↦ Z.step.new c (hnew c hc),
    ⟨fun c hc ↦ hgb ▸ Z.named c (hnew c hc), hgb ▸ Z.tabs⟩, fun c hc ⟨q, hq, hx⟩ ⟨p, hp, hin⟩ ↦ ?_, ?_, ?_, ?_,
    fun q hq ↦ ?_, fun r hr ↦ ⟨fun i hi ↦ ?_, fun q hx ↦ ?_⟩, fun q ⟨r, hr, hx⟩ ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hM] at hp
    exact Z.apart q (.inr ⟨c, Z.step.live c hc, ⟨p, hp.imp .inl (hte p).2, hin⟩, hq⟩) hx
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

/-- **From Prove's entry to `cpu::prove`'s call, or to the return with an error of the input, with what the next call needs** (`ReturnKept`), or to a stop of `start` (`S`). The premises are
those of `prove_to_cpu_prove_kept`, but for `hdrop`, which is for each runtime, and so are the facts at `cpu::prove`'s call, but for `ArgsOk`. -/
theorem prove_to_return {S : MachineState → Prop} {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {Sf : Nat} (he : EntryHyp b x R)
    (hX : ExtraAt X tb b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0) (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hh : HoleUnmapped b.m0.dmem) (hr : ReadyCall b.σ₀ tb cell off M t b.m0.dmem) (hs : MemSafe proveImageAll b.σ₀ M) (hm : ∀ p, M p → (b.m0.dmem.get? p).isSome)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) (hR : ∀ p, R p → ¬ InHole p)
    (hcall : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hstart : StartEnds S PR b tb x R) (hpath : addrOf hrkPathError ≠ 0) (hkeys : ∀ p, M p → ¬ InRange (keysCell tb) 24 p)
    (hRm : ∀ p, R p → (b.m0.dmem.get? p).isSome) (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8)) (hfree : FreeSpec b.rt b.S)
    (hfree' : FreeSpec b.rt Sf) (hdrop : ∀ rt O, FreeSpec rt Sf → ProgramDropTo PR rt b.S O) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Kraken.label! cpuProveLabel ∧ ArgsOk b x ∧
      ∃ σ program bl, StartProgram x program ∧ CpuProvePreGot PR b.rt b.S σ x program bl x.rho st.data ∧
        SharedCall PR tb cell off b.σ₀ b.m0 (sharedMem tb (withTables M st.data.dmem) t) b.S σ program bl st.data ∧ ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧
        OffFrame b σ.live ∧ AtSlots b st.data ∧ ProgramApart bl st.data ∧ ExtraKept X b.m0.dmem b.S σ st.data) ∨ S st ∨
      (ReturnK C b tb x st ∧ ∃ σ t', ReturnKept b tb cell off R M X t' σ st.data)) ⟨b.m0, Host.addrOf b.k⟩ := by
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
  have hoff : OffFrame b σ'.live := fun c hc q hq hs' ↦ by
    by_cases hc0 : c ∈ b.σ₀.live
    · exact Fragment.not_apart (hla.2.2 c hc0).2.1 (he.noWrap _ objs_stack) hq hs' (hstk c hc0)
    · have h := obj_byte he' (.inl hs')
      exact (Z.at_.new_byte hc hc0 hq).elim h.2 fun hn ↦ none_some hn h.1
  have hcut := Z.at_.cut (Q := fun l ↦ OffFrame b l ∧ ((∀ c ∈ (σ'.without L).live, c ∈ l) ∧ NewOrOld (b.restart d (σ'.without L)) l) ∧ ∀ c ∈ l, c ∈ (σ'.without L).live ∨ c ∈ L) he' himg hla hh hA Z.post K
    ⟨hoff, ⟨fun _ hc ↦ (mem_without.mp hc).1, fun c hc ↦ (Classical.em (c ∈ L)).symm.imp (fun hL ↦ mem_without.mpr ⟨hc, hL⟩) fun hL _ hi ↦ .inr (Z.at_.gone' he' ⟨c, hL, inRange_offset hi⟩)⟩,
      fun c hc ↦ (Classical.em (c ∈ L)).symm.imp_left fun hL ↦ mem_without.mpr ⟨hc, hL⟩⟩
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
  refine (started_return (C := C) rfl Z.base K hp hL Z.step.apart (fun _ h ↦ h.2.1) (fun _ h ↦ h.2.2) hfree (hdrop _ _ (FreeSpec.hide hfree')) Z.given
    (at_watch hcut rfl hcut.p.hole (hcut.p.watch K))).mono fun st' h ↦ ?_
  rcases h with ⟨h, h0⟩ | ⟨hF, σ, hn, hH, hb, hnew⟩
  · exact .inl ⟨h.1, h.2.1, Z.at_call he' hcw hX himg hR (fun _ h ↦ h.1) h0 h⟩
  · obtain ⟨t', h⟩ := Z.kept hcw hX himg hn hH hb hnew
    exact .inr (.inr ⟨Z.at_.final he' hla hF, σ, t', h⟩)

end

end

#guard_axioms ProverAsm.Runtime.FreeSpec.track
#guard_axioms rtNow_unhide
#guard_axioms started_return
#guard_axioms Restarted.at_call
#guard_axioms prove_to_return

end ProverAsm.Contract.Prove
