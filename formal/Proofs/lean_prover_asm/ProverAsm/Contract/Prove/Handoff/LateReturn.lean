module

public import ProverAsm.Contract.Prove.HoldReturn
public import ProverX64V3Clmul.Execute.ExecOnce.AfterError
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# Prove's code after a call that changed the shared memory

`cpu::prove` runs the pool and may build `TABLE`, so after it the shared memory is not as it was, and `HoldReturn.lean` (which holds it) does not apply. Here Prove's own code after the call runs from
the entry `Ctx.lent`: its runtime is `sharedRt`, which owns the shared memory in its state, whatever its bytes are, and which tracks the entry's own blocks.

- `lent_base`, `at_lent`, `rtNow_lent`, `post_lent`: the entry, the cut at the call, the runtime at the call, and the call's result there;
- `lent_end`: the runtime itself at the return, with the shared memory in its state;
- `ReadyState.trim`: the ready state with its memory off the image's statics and off `KEYS`;
- `late_state`: `KeptState` there.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverX64V3Clmul.Shim
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverX64V3Clmul.Shim.StartK (startWrites keysCell)
open ProverX64V3Clmul.Hints (TableMem)
open ProverX64V3Clmul.Execute.ExecOnce (KeptState)
open EntryImage

@[expose] public section

/-- **The entry `b` with the runtime `rt`**, which owns also the bytes `F` at the entry, and shows the blocks `L`. -/
def _root_.ProverX64V3Clmul.Shim.Ctx.lent (b : ProverX64V3Clmul.Shim.Ctx) (rt : Runtime) (F : BitVec 64 → Prop) (L : List HeapBlock) : ProverX64V3Clmul.Shim.Ctx :=
  { b with rt := rt, σ₀ := { b.σ₀ with own := fun q ↦ b.σ₀.own q ∨ F q, live := L } }

/-- **The hole**, held unmapped. -/
def holeSet (d : DataMem) : HoldSet := ⟨InHole, [], d, fun _ ↦ 0, fun _ ↦ 0⟩

/-- **The runtime that Prove's code after the call sees**: the shared memory is its own, the hole `d` stays unmapped, each block that it shows meets `N`, and it owns each block of `L` from the time it is given back. -/
noncomputable def lentRt [Kraken.Labels] (rt : Runtime) (Sh : Shared) (K P : BitVec 64 → Prop) (N : HeapBlock → Prop) (L : List HeapBlock) (d : DataMem) : Runtime :=
  (((sharedRt rt Sh K P).hold (holeSet d)).watch fun s ↦ ∀ c ∈ s.live, N c).track L

/-- **The bytes `F` are off what the call from `b` uses**: its objects, the jump tables, the input's areas and the GOT slots; they are data memory, and not the runtime's. -/
structure LentOk [Host] (b : ProverX64V3Clmul.Shim.Ctx) (R F : BitVec 64 → Prop) : Prop where
  objs : ∀ o ∈ b.objs, ∀ q, InRange o.1 o.2 q → ¬ F q
  hjt : ∀ q, InRange b.hjt 64 q → ¬ F q
  areas : ∀ p, R p → ¬ F p
  got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ F (gotAddr l + BitVec.ofNat 64 i)
  mem : ∀ q, F q → (b.m0.dmem.get? q).isSome ∧ ¬ b.σ₀.own q

end

public section

section
variable [Host] {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {b : ProverX64V3Clmul.Shim.Ctx} {x : Input}
  {R F K P : BitVec 64 → Prop} {rt : Runtime} {L : List HeapBlock} {N : HeapBlock → Prop} {Sh : Shared} {r : Run}

/-- `b.lent` keeps the entry's facts (`EntryBase`), if each lent block was live at the entry. -/
theorem lent_base (he : EntryBase b x R) (O : LentOk b R F) (hL : ∀ c ∈ L, c ∈ b.σ₀.live) : EntryBase (b.lent rt F L) x R := by
  exact {
    input := he.input
    output := he.output
    stack := he.stack
    align := he.align
    df := he.df
    jt := he.jt
    noWrap := he.noWrap
    apart := he.apart
    notOwn := fun o ho i hi hx ↦ hx.elim (he.notOwn o ho i hi) (O.objs o ho _ (inRange_offset hi))
    gotApart := he.gotApart
    hintsJt := he.hintsJt
    hintsJtApart := he.hintsJtApart
    hintsJtOwn := fun i hi hx ↦ hx.elim (he.hintsJtOwn i hi) (O.hjt _ (inRange_offset hi))
    hintsJtGot := he.hintsJtGot
    areas := fun p hp ↦
      have ⟨h1, h2, h3, h4⟩ := he.areas p hp
      ⟨h1, h2, h3, fun hx ↦ hx.elim h4 (O.areas p hp)⟩
    got := ⟨fun l hl ↦ ⟨(he.got.1 l hl).1, (he.got.1 l hl).2.1, fun i hi hx ↦ hx.elim ((he.got.1 l hl).2.2 i hi) (O.got l hl i hi)⟩, fun c hc ↦ he.got.2.1 c (hL c hc), he.got.2.2⟩
    gotStack := he.gotStack }

/-- A run's facts at `b` are its facts at `b.lent`. -/
theorem runOk_lent (hr : RunOk PR b x r) : RunOk PR (b.lent rt F L) x r :=
  ⟨hr.encodes, hr.mainFrame, hr.areas, hr.start, hr.pbytes, hr.prog, hr.pslot, hr.pok, hr.pbl, hr.witness, hr.wlen, hr.wcap, hr.wptrLt, hr.shape,
    fun l hl i hi ↦ (hr.fresh l hl i hi).imp_left .inl, hr.nodup⟩

/-- **The cut before the call** at that entry. -/
theorem at_lent (he : EntryBase b x R) (O : LentOk b R F) {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 b.k b.m0 frameSize b.Out NoH callProve Q g s (rtRel b.σ₀.own)) :
    At2 (b.lent rt F L).k (b.lent rt F L).m0 frameSize (b.lent rt F L).Out NoH callProve Q g s (rtRel (b.lent rt F L).σ₀.own) := by
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, KeptOff.rel fun p hp hm ↦ hA.kept.off p (fun hx ↦ hp (.inl hx)) hm,
    fun p hp ↦ hA.frame p fun hx ↦ hp (hx.imp_right (Or.imp_right (Or.imp_left (Or.imp_left .inl)))), fun j a n hr hn i hi ho ↦ ?_, fun _ hr ↦ (by cases hr), hA.p⟩
  rcases ho with (ho | ho) | ho
  · exact hA.outer j a n hr hn i hi (.inl ho)
  · -- a region of the cut is one of the entry's objects or a GOT slot
    have h6 : j < 6 := base_index (A := callProve) rfl hr
    have hm := ProverX64V3Clmul.Shim.base_regions rfl rfl hA h6 hr
    have hx : InRange a n (a + BitVec.ofNat 64 i) := inRange_offset hi
    simp only [Ctx.baseRegions, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact O.objs (b.base - BitVec.ofNat 64 b.S, b.S + frameSize + 8) (List.mem_cons_self ..) _
        (stack_of_frame he (o := 0) (n := frameSize + 8) (by omega) (by rwa [BitVec.add_zero])) ho
    · exact O.objs (b.inp, 192) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ hx ho
    · exact O.objs (b.outp, 32) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _ hx ho
    · exact O.got "free" (by decide) i hi ho
    · exact O.got "memcpy" (by decide) i hi ho
    · exact O.objs (b.jt, 20) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) _ hx ho
  · exact hA.outer j a n hr hn i hi (.inr ho)

omit [Host] in
/-- Holding the hole does not change the live blocks. -/
@[simp] theorem holeSet_live (s : RtState) (d : DataMem) : (s.hold (holeSet d)).live = s.live := by
  simp [RtState.hold, holeSet]

omit [Host] in
/-- The hole is held at `s`, in `d'`, if it is unmapped in both memories, the live blocks are apart, and no thread has storage or a number at `s`. -/
theorem hole_held {s : RtState} {d d' : DataMem} (h : HoleUnmapped d) (h' : HoleUnmapped d') (hl : LiveApart s d') (ht : s.tls = (fun _ ↦ 0) ∧ s.thr = fun _ ↦ 0) : Held (holeSet d) s d' where
  same q hq := (Option.isNone_iff_eq_none.mp (h' q hq)).trans (Option.isNone_iff_eq_none.mp (h q hq)).symm
  mapped _ hq hn := absurd hq hn
  hole q hq _ := h q hq
  own _ hq hn := absurd hq hn
  vis c hc _ i hi hq := isNone_not_some (h' _ hq) ((hl.2.2 c hc).1 i hi)
  hid _ hc := absurd hc List.not_mem_nil
  disj := hl.2.1
  threads := ht

/-- The hole is held at the call: its stack and the GOT slots are data memory. -/
theorem hole_heldAt {S : Nat} {σ : RtState} {H : BitVec 64 → Prop} {m : MachineData} (hv : RtPre (sharedRt b.rt Sh K P) S (view σ H K) m) (hu : HoleUnmapped m.dmem) :
    HeldAt (holeSet m.dmem) S (view σ H K) m :=
  { hole_held hu hu hv.2.2.1 ⟨rfl, rfl⟩ with
    stack := fun q hq hs ↦ by
      obtain ⟨i, hi, rfl⟩ := range_offset hs
      exact isNone_not_some (hu _ hq) (hv.1.2.2 i hi)
    got := fun l hl i hi hq ↦ isNone_not_some (hu _ hq) ((hv.2.2.2.2.1.1 l hl).1.1 i hi) }

/-- **The runtime at the call.** -/
theorem rtNow_lent {S : Nat} {σ : RtState} {H : BitVec 64 → Prop} {m : MachineData} (hv : RtPre (sharedRt b.rt Sh K P) S (view σ H K) m) (hu : HoleUnmapped m.dmem)
    (hL : ∀ c ∈ L, c ∈ (view σ H K).live) (hN : ∀ c ∈ (view σ H K).live, N c) (hh : ∀ q, InHole q → b.Fresh q) (hf : ∀ q, (view σ H K).own q → b.Fresh q ∨ F q) :
    RtNow (b.lent (lentRt b.rt Sh K P N L m.dmem) F L) ((view σ H K).hold (holeSet m.dmem)) m.dmem := by
  have hH := hole_heldAt hv hu
  have hN' : ∀ c ∈ ((view σ H K).hold (holeSet m.dmem)).live, N c := by rwa [holeSet_live]
  exact ⟨⟨_, (track_self (by rwa [holeSet_live])).symm, ⟨_, rfl, hv.2.1, hH.toHeld⟩, hN'⟩, liveApart_hold hv.2.2.1 hH.toHeld, gotSlots_hold hv.2.2.2.2.1 hH.got,
    fun q ho ↦ (ho.elim (hf q) fun hq ↦ .inl (hh q hq)).elim (·.imp_left .inl) fun h ↦ .inl (.inr h)⟩

/-- The lent runtime has `free`'s contract if `rt` has it, at the same stack. -/
theorem free_lent {S : Nat} {d : DataMem} (h : FreeSpec rt S) : FreeSpec (lentRt rt Sh K P N L d) S :=
  ((h.shared Sh K P).hold.watch fun _ _ hs hx c hc ↦ hx c (hs hc)).track L

/-- So has `memcpy`: the lent runtime has the fixed bytes of `rt`. -/
theorem memcpy_lent {S : Nat} {d : DataMem} (h : MemcpySpec rt S) : MemcpySpec (lentRt rt Sh K P N L d) S :=
  (h.shared Sh K P).of_inv fun _ d ⟨_, e1, ⟨r, e2, hi, _⟩, _⟩ ↦ ⟨r, d, hi, fun _ hq ↦ ⟨by rw [e1, e2]; exact .inl (.inl hq), rfl⟩⟩

/-- `post_lent` with the facts at the call for another shared memory `Sh0`. -/
theorem post_lent_at {Sh0 : Shared} {S ρ : Nat} {σ σ' : RtState} {H H' : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {m m' : MachineData}
    (h : CpuProveEnd C (sharedRt b.rt Sh K P) S (view σ H K) (view σ' H' K) x program ρ m m') (hv : RtPre (sharedRt b.rt Sh0 K P) S (view σ H K) m) (hu : HoleUnmapped m.dmem)
    (hu' : HoleUnmapped m'.dmem) (hres : ∀ q, InRange (reg m .rdi) 296 q → (m.dmem.get? q).isSome)
    (hL : ∀ c ∈ L, c ∈ (view σ H K).live) (hL' : ∀ c ∈ L, c ∈ (view σ' H' K).live) (hN : ∀ c ∈ (view σ' H' K).live, N c) :
    CpuProvePostM C (lentRt b.rt Sh K P N L m.dmem) S ((view σ H K).hold (holeSet m.dmem)) x program ρ m m' := by
  obtain ⟨⟨hr, ho⟩, h2, h3, bl, h4, h5⟩ := h
  have g : ∀ q, ¬ Gone L ((view σ' H' K).hold (holeSet m.dmem)) q := fun q ⟨l, h1, h2, _⟩ ↦ h2 (by rw [holeSet_live]; exact hL' l h1)
  have hh := RtPostRel.hold hr (hole_heldAt hv hu) (fun q hq hx ↦ isNone_not_some (hu q hq) (hres q hx)) ⟨fun q hq _ ↦ hu' q hq, fun _ hc ↦ absurd hc List.not_mem_nil,
    fun c hc _ i hi hq ↦ isNone_not_some (hu' _ hq) ((hr.2.2.1.2.2 c hc).1 i hi)⟩
  have hp := rtPostRel_track (L := L) ((rtPostRel_watch (X := fun s ↦ ∀ c ∈ s.live, N c)).2 ⟨hh, by rwa [holeSet_live]⟩) (fun q h ↦ (g q h).elim) (fun _ _ _ _ h ↦ g _ h) (fun _ _ _ _ h ↦ g _ h)
  rw [track_self (by rwa [holeSet_live]), track_self (by rwa [holeSet_live])] at hp
  refine ⟨_, ⟨hp, fun q hq ↦ hq.elim (fun hq ↦ (ho q hq).imp_left .inl) fun hq ↦ .inl (.inr hq)⟩, h2, fun c hc h0 ↦ ?_, bl, h4, h5.1, fun c hc ↦ ⟨(h5.2 c hc).1, ?_, fun i hi ↦ ((h5.2 c hc).2.2 i hi).imp_left .inl⟩⟩
  · rw [holeSet_live] at hc ⊢
    exact h3 c hc h0
  · rw [holeSet_live]
    exact (h5.2 c hc).2.1

/-- **The call's result** at that runtime. `hres`: the result is data memory. -/
theorem post_lent {S ρ : Nat} {σ σ' : RtState} {H H' : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {m m' : MachineData}
    (h : CpuProveEnd C (sharedRt b.rt Sh K P) S (view σ H K) (view σ' H' K) x program ρ m m') (hv : RtPre (sharedRt b.rt Sh K P) S (view σ H K) m) (hu : HoleUnmapped m.dmem)
    (hu' : HoleUnmapped m'.dmem) (hres : ∀ q, InRange (reg m .rdi) 296 q → (m.dmem.get? q).isSome)
    (hL : ∀ c ∈ L, c ∈ (view σ H K).live) (hL' : ∀ c ∈ L, c ∈ (view σ' H' K).live) (hN : ∀ c ∈ (view σ' H' K).live, N c) :
    CpuProvePostM C (lentRt b.rt Sh K P N L m.dmem) S ((view σ H K).hold (holeSet m.dmem)) x program ρ m m' :=
  post_lent_at h hv hu hu' hres hL hL' hN

/-- **The runtime itself at the return**, with the shared memory in its state, and the hole unmapped. -/
theorem lent_end {s : RtState} {d d0 : DataMem} (hn : RtNow (b.lent (lentRt b.rt Sh K P N L d0) F L) s d) (hla : LiveApart b.σ₀ b.m0.dmem) (hL : ∀ c ∈ L, c ∈ b.σ₀.live)
    (hLF : ∀ c ∈ L, ∀ q, InRange c.1 c.2 q → ¬ F q) :
    ∃ r H, b.rt.Inv r d ∧ LiveApart r d ∧ GotSlots r d ∧ Sh.At r d H ∧ Fixed K P r d ∧ HoleUnmapped d ∧ (∀ q, r.own q ∨ HeldMem r H q → b.Fresh q ∨ F q) ∧
      (∀ c ∈ L, c ∈ r.live ∧ ¬ Meets H c) ∧ ∀ c ∈ r.live, N c ∨ ∀ q, InRange c.1 c.2 q → b.Fresh q ∨ F q := by
  obtain ⟨⟨s0, rfl, ⟨_, rfl, ⟨r, H, d₁, rfl, h1, h2, ⟨h3, h4⟩, h5⟩, hH⟩, hX⟩, hl, hg, hf⟩ := hn
  have hl := liveApart_unhold (liveApart_untrack hl) hH
  have hg := (gotSlots_unhold (gotSlots_untrack hg) hH).1
  have hX : ∀ c ∈ (view r H K).live, N c := by
    have hX : ∀ c ∈ ((view r H K).hold (holeSet d0)).live, N c := hX
    rwa [holeSet_live] at hX
  have back : ∀ {q}, (b.lent (lentRt b.rt Sh K P N L d0) F L).Fresh q → b.Fresh q ∨ F q := fun h ↦ h.elim (·.imp_left .inl) fun h ↦ .inl (.inr h)
  have hf1 : ∀ q, r.own q ∨ HeldMem r H q → b.Fresh q ∨ F q := fun q hq ↦ back (hf q (.inl (.inl (hq.imp_right .inl))))
  have hlr : LiveApart r d := by
    refine ⟨h2.1, h2.2.1, fun c hc ↦ ⟨fun i hi ↦ ?_, (h2.2.2 c hc).2⟩⟩
    by_cases hm : Meets H c
    · rw [h5 _ (.inr (.inl (.inr ⟨c, hc, hm, inRange_add hi⟩)))]
      exact (h2.2.2 c hc).1 i hi
    · exact (hl.2.2 c (mem_view.mpr ⟨hc, hm⟩)).1 i hi
  refine ⟨r, H, b.rt.inv_frame r d₁ _ h1 fun p hp ↦ h5 p (.inl hp), hlr, ⟨fun l hl ↦ ⟨(hg.1 l hl).1, (hg.1 l hl).2.1, fun i hi ho ↦ (hg.1 l hl).2.2 i hi (.inl ho)⟩, fun c hc ↦ ?_, hg.2.2⟩,
    Sh.step h3 ⟨rfl, rfl⟩ hlr (fun p hp ↦ h5 p (.inr (.inl (.inl hp)))) (fun p hp ↦ (Sh.off h3 p hp).2.1) (fun _ hb _ ↦ hb) (fun _ hb ↦ .inl hb),
    ⟨fun p hp ↦ by rw [h5 p (.inr (.inr hp))]; exact h4.bytes p hp, h4.live⟩, fun q hq ↦ hH.isNone hq hq, hf1, fun c hc ↦ (mem_view (K := K)).mp (Classical.byContradiction fun hn ↦ ?_),
    fun c hc ↦ ?_⟩
  · by_cases hm : Meets H c
    · exact fun l hl i hi hin ↦ (hg.1 l hl).2.2 i hi (.inr (.inl (.inr ⟨c, hc, hm, hin⟩)))
    · exact hg.2.1 c (mem_view.mpr ⟨hc, hm⟩)
  · obtain ⟨hm, -, -, -, h0, -⟩ := hla.2.2 c (hL c hc)
    rcases back (hf (c.1 + BitVec.ofNat 64 0) (.inr ⟨c, hc, fun hx ↦ hn (by rwa [holeSet_live] at hx), inRange_offset h0⟩)) with (h | h) | h
    · exact hla.1 c (hL c hc) 0 h0 h
    · exact isNone_not_some h (hm 0 h0)
    · exact hLF c hc _ (inRange_offset h0) h
  · by_cases hm : Meets H c
    · exact .inr fun q hq ↦ hf1 q (.inr (.inr ⟨c, hc, hm, hq⟩))
    · exact .inl (hX c (mem_view.mpr ⟨hc, hm⟩))

/-- **The end of Prove with less asked of the shared memory.** -/
theorem ended_weaken {Sh' : Shared} {C : Callees (EntryTypes Trace Block)} {r : Run} {d : DataMem} {st : MachineState} (hS : ∀ {σ d H}, Sh'.At σ d H → Sh.At σ d H)
    (h : Ended C (b.lent (lentRt b.rt Sh' K P N L d) F L) x r st) : Ended C (b.lent (lentRt b.rt Sh K P N L d) F L) x r st := by
  obtain ⟨h1, ⟨_, ⟨_, rfl, ⟨_, rfl, ⟨r, H, d₁, rfl, g1, g2, ⟨g3, g4⟩, g5⟩, hH⟩, hX⟩, hl, hg, hf⟩, h2⟩ := h
  exact ⟨h1, ⟨_, ⟨_, rfl, ⟨_, rfl, ⟨r, H, d₁, rfl, g1, g2, ⟨hS g3, g4⟩, g5⟩, hH⟩, hX⟩, hl, hg, hf⟩, h2⟩

end

section
variable [Kraken.Labels] {σ : RtState} {tb : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} {d : DataMem}

/-- **The ready state holds its memory without the image's statics and without `KEYS`**, which none of its parts needs. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.ReadyState.trim (h : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) off M d) (hl : ImageLink proveImageAll tb) (ho : ScratchDtpoff off)
    (himg : ∀ r ∈ imageList tb, ∀ q, InRange r.1 r.2 q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) (hw : WorkersOff σ tb off d)
    (hkey : ∀ q, OwnThread tb (tb + addrOf workerIdDtpoffLabel) off q → ¬ InRange (keysCell tb) 24 q) :
    ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) off (fun q ↦ (M q ∧ ¬ InRegions proveImageAll.writable q) ∧ ¬ InRange (keysCell tb) 24 q) d := by
  have h := h.offStatics hl ho himg hw
  have live : ∀ {b : BitVec 64 × Nat} {q}, b ∈ σ.live → InRange b.1 b.2 q → ¬ InRange (keysCell tb) 24 q := fun hb hq hk ↦
    himg (keysCell tb, 24) (List.mem_append_right _ (List.mem_map.2 ⟨_, ready_listed.2.2.2.2.2.1, rfl⟩)) _ hk _ hb hq
  exact { h with
    pool := by
      rcases h.pool with hc | ⟨T, pool, wp, sc, e1, e2, hr, hpl, hin⟩
      · obtain ⟨line, h1, h2⟩ := hc.scratch
        exact .inl { hc with
          scratch := ⟨line, h1, fun p hp ↦ ⟨⟨(h2 p hp).1, live ((h1 0 Nat.one_pos).2.1 (line_ne hp)) hp⟩, (h2 p hp).2⟩⟩ }
      · have tls : ∀ {i q}, i < T → TlsByte sc i q → ¬ InRange (keysCell tb) 24 q := fun {i q} hi hq ↦ by
          rcases Nat.eq_zero_or_pos i with rfl | h0
          · unfold TlsByte ThreadWord at hq
            rw [e1, e2] at hq
            exact hkey _ (hq.imp_right fun hq ↦ .inl (hq.resolve_right fun h ↦ absurd h.1 (Nat.lt_irrefl 0)))
          · exact fun hk ↦ (hpl (by omega)).words i h0 hi q hq (.inl ⟨(tb + addrOf keysDtpoffLabel, 24), by simp [topoStatics, e1], hk⟩)
        refine .inr ⟨T, pool, wp, sc, e1, e2, hr, hpl, fun p hp ↦ ⟨⟨(hin p hp).1, ?_⟩, (hin p hp).2⟩⟩
        rcases hp with hq | ⟨r, hr', hq⟩ | ⟨i, hi, hq⟩ | ⟨h2, ⟨i, h0, hi, hq | hq⟩ | ⟨i, h0, hi, hq⟩⟩
        · obtain ⟨c, hc, hx⟩ := poolMem_live (cold := none) hr hq
          exact live hc hx
        · obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.mp hr'
          have hi := List.mem_range.mp hi
          rcases List.mem_cons.mp hr' with rfl | hr'
          · exact tls hi (.inl hq)
          · obtain rfl := List.mem_singleton.mp hr'
            exact live (line_live (cold := none) hr hi hq) hq
        · exact tls hi (.inr hq)
        · exact live ((hr.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).1 hq
        · exact tls hi (.inr (.inr ⟨h0, hq⟩))
        · exact tls hi (.inr (.inl hq))
    tablesMem := fun p hp ↦ ⟨h.tablesMem p hp, let ⟨_, hb, hx⟩ := hp; live (gPow_live h.tables hb) hx⟩
    thread := fun p hp ↦ ⟨h.thread p hp, hkey p hp⟩ }

end

end

#guard_axioms at_lent
#guard_axioms post_lent
#guard_axioms lent_end
#guard_axioms ProverAsm.Contract.Prove.EntryImage.ReadyState.trim

end ProverAsm.Contract.Prove
