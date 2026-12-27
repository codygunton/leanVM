module

public import ProverAsm.Contract.Prove.HoldProve
public import ProverX64V3Clmul.Shim.Main
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.Shim.Cuts
import all ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts
public meta import ProverX64V3Clmul.Shim.Heap
public meta import ProverX64V3Clmul.Shim.Start

/-!
# The image's bytes from `leanvm_prover_prove`'s entry to `cpu::prove`'s

`entry_held`: the entry's machine proof (`entry_spec`) for an entry that holds the bytes `F` (`ImageOff`), so that
`start` and `cpu::prove` are called with them held: their contracts are premises at the runtime `rt.hold F d₀`, with
`d₀` the entry's memory. The conclusion is `entry_spec`'s own `Final` at the runtime `rt`.

`Final` does not name the runtime's invariant, so `entry_spec` at `rt.hold F d₀` would give `Final` with the bytes `F`
among those the call may change. So the four steps from the entry to `cpu::prove`'s return are done here at
`b.hold F` (`entry_held`, `started_held`, `startOk_held`, `prove_held`: the steps of `Shim/Main.lean`,
`Shim/Started.lean` and `Shim/Prove.lean`), and each exit goes back to `b` (`at_base`): the bytes `F` are then as at the
entry. The steps past `cpu::prove`'s return are those of `Shim/Copy.lean`, at `b`.
-/

namespace ProverAsm.Contract.Prove

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverX64V3Clmul.Shim

@[expose] public section

/-- The entry `b` with the runtime that holds the bytes `F`, as they are in the entry's memory. -/
def _root_.ProverX64V3Clmul.Shim.Ctx.hold (b : Ctx) (F : BitVec 64 → Prop) : Ctx :=
  { b with rt := b.rt.hold F b.m0.dmem, σ₀ := b.σ₀.hold F }

/-- **The bytes `F` at the entry `b`** are data memory, none of the runtime's, and in no live heap block, and off what
the entry and `start` use: the entry's objects, the GOT slots, the hint map's jump table, `start`'s static data and the
input's areas `R`. -/
structure ImageOff [Kraken.Labels] (b : Ctx) (F R : BitVec 64 → Prop) : Prop where
  mapped : ∀ q, F q → (b.m0.dmem.get? q).isSome
  own : ∀ q, F q → ¬ b.σ₀.own q
  live : ∀ l ∈ b.σ₀.live, ∀ i < l.2, ¬ F (l.1 + BitVec.ofNat 64 i)
  objs : ∀ o ∈ b.objs, ∀ i < o.2, ¬ F (o.1 + BitVec.ofNat 64 i)
  got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ F (gotAddr l + BitVec.ofNat 64 i)
  hintsJt : ∀ i < 64, ¬ F (b.hjt + BitVec.ofNat 64 i)
  statics : ∀ r ∈ staticRegions, ∀ i < r.2, ¬ F (r.1 + BitVec.ofNat 64 i)
  areas : ∀ p, R p → ¬ F p

section
variable [Host] {b c : Ctx} {F R : BitVec 64 → Prop} {x : Input}

theorem staticsContent_hold {σ : RtState} {d : DataMem} (h : StaticsContent σ d)
    (hF : ∀ r ∈ staticRegions, ∀ i < r.2, ¬ F (r.1 + BitVec.ofNat 64 i)) : StaticsContent (σ.hold F) d :=
  ⟨⟨fun i hi ho ↦ ho.elim (h.1.1 i hi)
    (hF ProverX64V3Clmul.Shim.ProgramNew.tablesRegion (by simp [staticRegions]) i hi), h.1.2⟩, h.2⟩

/-- **The bytes `F` are held at the entry**, `S` bytes of stack below its frame. -/
theorem ImageOff.heldAt (h : ImageOff b F R) (he : EntryHyp b x R) : HeldAt F b.m0.dmem b.S b.σ₀ b.m0 where
  same _ _ := rfl
  mapped := h.mapped
  own := h.own
  live := h.live
  stack q hq hs := by
    refine (OffObjs.range (F := F) h.objs (b := (b.base - BitVec.ofNat 64 b.S, b.S + frameSize + 8))
      (by simp [Ctx.objs])) q hq ?_
    have h1 := stack_toNat he
    have h2 := he.noWrap (b.base - BitVec.ofNat 64 b.S, b.S + frameSize + 8) (by simp [Ctx.objs])
    have h3 := he.rsp
    have h4 : (rspOf b.m0 - BitVec.ofNat 64 b.S).toNat = (rspOf b.m0).toNat - b.S := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    unfold NoWrap at h2
    dsimp only at h2 ⊢
    unfold scratchRet at hs
    rw [inRange_iff (by omega)] at hs ⊢
    omega
  got := h.got

/-- **The entry's state at the runtime that holds `F`.** -/
theorem entryHyp_hold (he : EntryHyp b x R) (h : ImageOff b F R) : EntryHyp (b.hold F) x R where
  input := he.input
  output := he.output
  stack := he.stack
  align := he.align
  rt := he.rt.hold (h.heldAt he)
  df := he.df
  jt := he.jt
  noWrap := he.noWrap
  apart := he.apart
  notOwn o ho i hi hx := hx.elim (he.notOwn o ho i hi) (h.objs o ho i hi)
  gotApart := he.gotApart
  hintsJt := he.hintsJt
  hintsJtApart := he.hintsJtApart
  hintsJtOwn i hi hx := hx.elim (he.hintsJtOwn i hi) (h.hintsJt i hi)
  hintsJtGot := he.hintsJtGot
  statics := by
    obtain ⟨h1, gb, h2, h3, h4⟩ := he.statics
    exact ⟨staticsContent_hold h1 h.statics, gb, fun d' hd ↦ staticsContent_hold (h2 d' hd) h.statics, h3,
      fun r hr i hi hx ↦ hx.elim (h4 r hr i hi) (h.statics r hr i hi)⟩
  areas p hp := by
    obtain ⟨h1, h2, h3, h4⟩ := he.areas p hp
    exact ⟨h1, h2, h3, fun hx ↦ hx.elim h4 (h.areas p hp)⟩

/-! ## From the runtime that holds `F` back to the entry's -/

theorem rtNow_base (hc : c = b.hold F) {σ : RtState} {d : DataMem} (h : RtNow c σ d) :
    ∃ r : RtState, σ = r.hold F ∧ RtNow b r d ∧ Held F b.m0.dmem r d := by
  subst hc
  obtain ⟨⟨r, rfl, h1, hH⟩, ⟨h2, h3, h4⟩, ⟨h5, h6, h7⟩, h8⟩ := h
  exact ⟨r, rfl, ⟨h1, ⟨fun l hl i hi ho ↦ h2 l hl i hi (.inl ho), h3, h4⟩,
    ⟨fun l hl ↦ ⟨(h5 l hl).1, (h5 l hl).2.1, fun i hi ho ↦ (h5 l hl).2.2 i hi (.inl ho)⟩, h6, h7⟩,
    fun a ho ↦ (h8 a (.inl ho)).imp_left fun hx ↦ hx.resolve_right fun hf ↦ hH.own a hf ho⟩, hH⟩

variable {todo : List HeapBlock} {dh d : DataMem}

theorem rt_held (hc : c = b.hold F) (h : Rt c todo dh d) :
    ∀ q, F q → d.get? q = b.m0.dmem.get? q ∧ (d.get? q).isSome := by
  obtain ⟨σ, hn, -⟩ := h
  obtain ⟨r, -, -, hH⟩ := rtNow_base hc hn
  exact fun q hq ↦ ⟨hH.same q hq, hH.isSome hq⟩

theorem freshB_base (hc : c = b.hold F) {r : RtState} (hH : Held F b.m0.dmem r d) {l : HeapBlock} (hl : l ∈ r.live)
    (h : FreshB c l) : FreshB b l := fun i hi ↦ by
  subst hc
  exact (h i hi).imp_left fun hx ↦ hx.resolve_right (hH.live l hl i hi)

theorem rt_base (hc : c = b.hold F) (h : Rt c todo dh d) : Rt b todo dh d := by
  obtain ⟨σ, hn, h1, h2⟩ := h
  obtain ⟨r, rfl, hr, hH⟩ := rtNow_base hc hn
  exact ⟨r, hr, h1, fun l hl ↦ ⟨(h2 l hl).1, freshB_base hc hH (h2 l hl).1 (h2 l hl).2.1, (h2 l hl).2.2⟩⟩

variable {PR : ProgramRepr} {r : Run}

theorem runOk_base (hc : c = b.hold F) (hr : RunOk PR c x r) (h : Rt c (r.elems 0 ++ r.wb ++ r.bl) dh d) :
    RunOk PR b x r := by
  have hf : ∀ l ∈ r.bl ++ wBlocks r.dh r.wptr r.wlen r.wcap, FreshB b l := fun l hl ↦ by
    obtain ⟨σ, -, -, h2⟩ := rt_base hc h
    rw [wBlocks_eq] at hl
    exact (h2 l (List.mem_append.mpr (List.mem_append.mp hl).symm)).2.1
  subst hc
  exact ⟨hr.encodes, hr.mainFrame, hr.areas, hr.start, hr.pbytes, hr.prog, hr.pslot, hr.pok, hr.pbl, hr.witness,
    hr.wlen, hr.wcap, hr.wptrLt, hr.shape, hf, hr.nodup⟩

theorem slot_base (hc : c = b.hold F) (h : SlotOk c x r) : SlotOk b x r := by
  subst hc
  exact ⟨h.prog, h.wcap, h.wptr, h.wlen, h.outp, h.pub⟩

theorem pf_base {Trace Block : Type} {C : Callees (EntryTypes Trace Block)} (hc : c = b.hold F) {dp : DataMem}
    {rb pend : List HeapBlock} {L N : Nat} {g : Nat → BitVec 64} {m : MachineData} (h : PF C c x r dp rb pend L N g m) :
    PF C b x r dp rb pend L N g m := by
  have hrt := rt_base hc h.rt
  subst hc
  exact ⟨hrt, h.df, h.gw, h.agree, h.rate, h.buf, h.outp, h.res⟩

/-- **A cut of the entry at the runtime that holds `F` is one at the entry's own runtime**, if the bytes `F` there
are as at the entry. -/
theorem at_base (hc : c = b.hold F) {A : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : At2 c.k c.m0 frameSize c.Out NoH A P g s (rtRel c.σ₀.own)) (hb : A.born = [])
    (hF : ∀ q, F q → s.data.dmem.get? q = b.m0.dmem.get? q ∧ (s.data.dmem.get? q).isSome) (hP : P' g s.data) :
    At2 b.k b.m0 frameSize b.Out NoH A P' g s (rtRel b.σ₀.own) := by
  subst hc
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, KeptOff.rel fun p hp hm ↦ ?_, fun p hp ↦ ?_, fun r a n hr hn i hi ho ↦ ?_,
    fun r hr ↦ ?_, hP⟩
  · by_cases hf : F p
    · exact (hF p hf).2
    · exact hA.kept.off p (fun hx ↦ hp (hx.resolve_right hf)) hm
  · by_cases hf : F p
    · exact (hF p hf).1
    · refine hA.frame p fun hx ↦ hp (hx.imp_right (Or.imp_right (Or.imp_left (Or.imp_left ?_))))
      exact fun hx ↦ hx.resolve_right hf
  · exact hA.outer r a n hr hn i hi (ho.imp_left .inl)
  · rw [hb] at hr
    cases hr

end

/-! ## The entry's steps -/

section
variable [Host] {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {b c : Ctx} {x : Input}
  {F R : BitVec 64 → Prop} {r : Run}

/-- **The hypotheses of the entry that holds `F`**: `Hyps`, with the contracts of `start` and of `cpu::prove` at the
runtime that holds `F`, and `F`'s place at the entry. -/
structure HeldHyps (PR : ProgramRepr) (C : Callees (EntryTypes Trace Block)) (b : Ctx) (F : BitVec 64 → Prop)
    (x : Input) (R : BitVec 64 → Prop) : Prop where
  he : EntryHyp b x R
  off : ImageOff b F R
  hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k
  hstart : StartSpec PR (b.rt.hold F b.m0.dmem) b.S (fun _ ↦ False)
  hcpu : CpuProveSpec PR C (b.rt.hold F b.m0.dmem) b.S x
  hfree : FreeSpec b.rt b.S
  hdrop : ProgramDropSpec PR b.rt b.S
  hmemcpy : MemcpySpec b.S

theorem HeldHyps.held (G : HeldHyps PR C b F x R) : EntryHyp (b.hold F) x R := entryHyp_hold G.he G.off

/-- **`prove_final` with the bytes `F` held** up to `cpu::prove`'s return. -/
theorem prove_held (hc : c = b.hold F) (H : Hyp PR b x R r) (he : EntryHyp c x R) (hr : RunOk PR c x r)
    (hcpu : CpuProveSpec PR C c.rt c.S x)
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH callProve (QCall c x r) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C b x) s := by
  have hpl : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k := by rw [hc]; exact H.hp
  have hp := hA.p
  refine At2.walk hpl hA wCallProve ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hA0 : callProve.rs[0]? = some (17, frameSize + 8) := rfl
  have hfs : frameSize = 912 := rfl
  obtain ⟨hrt1, hk1, hsame⟩ := leaf_rt he rfl hA hm (lim := [(0, 0, 8)]) (by heavy_decide) (by rfl)
    hp.rt
  obtain ⟨σ, hn1, ht1⟩ := hrt1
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
  have hpre : CpuProvePre PR c.rt c.S σ x r.program r.bl x.rho s1.data := by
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
    refine ⟨rtpre_of he hn1 hk1 hrsp1, hdf1, ?_, hlive,
      fun b hb ↦ hfresh b (by simp [hb]), ?_,
      ⟨r.elems 0 ++ r.wb, fun d' hd' ↦ ?_, fun b hb ↦ hfresh b (List.mem_append_left _ hb)⟩, ?_,
      fun j hj ↦ ?_, ?_, ?_, ?_⟩
    · rw [hrsi]
      refine hr.programAt (fun i hi ↦ ?_) fun b hb i hi ↦ (ht1.2 b (by simp [hb])).2.2.1 i hi
      rw [addr_add, hkeep _ (by omega) (by rw [hr.pbytes] at hi; omega), ← addr_add]
      exact prog_at' hA0 hA hr hp.gw (fun w hw ↦ by simp [callProve, mk, hw]) i hi
    · rw [hrdx, hp.gw.wptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr.wptrLt]
      exact witness_frame hr fun b hb i hi ↦ (ht1.2 b (List.mem_append_left _ hb)).2.2.1 i hi
    · rw [hrdx, hp.gw.wptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr.wptrLt]
      exact witness_frame hr fun b hb i hi ↦
        (hd' b hb i hi).trans ((ht1.2 b (List.mem_append_left _ hb)).2.2.1 i hi)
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
  -- The ghosts past the call: the result's words (`70` on), the others the cut's.
  have hg' : ∀ d j, (j < 70 ∨ 83 ≤ j) → gC [] [] resM13 (callProve.envAt c.k g s.data) d j = g j :=
    fun d j hj ↦ by
      simp only [gC, List.find?_nil, resM13_none hj]
      rfl
  have hscr : ∀ a, scratch s1.data c.S a → c.Below a := fun a h ↦ by
    unfold scratch at h
    rwa [hrsp1] at h
  refine Eventually.bind (At2.callS (Stp := AtAllocFailure) (H' := NoH) hA hm hpc
    (Pc := CpuProvePre PR c.rt c.S σ x r.program r.bl x.rho)
    (Qc := CpuProvePostM C c.rt c.S σ x r.program x.rho)
    (hcpu σ r.program r.bl x.rho ⟨r.A, r.pI, r.pH, r.pA, r.pNB, r.pNL, r.pS, r.pE, r.pV, r.o,
      hr.encodes, hr.mainFrame, hr.areas, hr.start⟩) hpre rfl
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
      exact post_final H (at_base hc h rfl (rt_held hc hp2.rt) (pf_base hc hp2))
    · exact .done _ (.inr h)

/-- **`startOk_final` with the bytes `F` held** up to `cpu::prove`'s return. -/
theorem startOk_held (hc : c = b.hold F) (G : HeldHyps PR C b F x R) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH startOk (QStartOk PR c x) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C b x) s := by
  obtain ⟨r, hr, hrt, hdf, hg66, hg67, hd, hso⟩ := hA.p
  have he : EntryHyp c x R := by rw [hc]; exact G.held
  have hpl : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k := by rw [hc]; exact G.hp
  have hcpu : CpuProveSpec PR C c.rt c.S x := by rw [hc]; exact G.hcpu
  have hrb := runOk_base hc hr hrt
  have hAb := at_base (P' := QStartOk PR b x) hc hA rfl (rt_held hc hrt)
    ⟨r, hrb, rt_base hc hrt, hdf, hg66, hg67, hd, slot_base hc hso⟩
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
      (to_entry G.he rfl hAb (rt_base hc hrt) (fun _ _ _ _ ↦ rfl) hdf hm hpc hok rfl hcv (by rw [hW]; exact hgw)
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
    refine prove_held hc ⟨G.he, hrb, G.hp, G.hfree, G.hdrop, G.hmemcpy⟩ he hr hcpu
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

/-- **`started_final` with the bytes `F` held** up to `cpu::prove`'s return. -/
theorem started_held (hc : c = b.hold F) (G : HeldHyps PR C b F x R) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH started (QStarted PR c x) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C b x) s := by
  have he : EntryHyp c x R := by rw [hc]; exact G.held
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
      have hAb := at_base (P' := fun _ _ ↦ True) hc hA rfl (rt_held hc (todo := []) (dh := s.data.dmem)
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

/-- **`entry_final` with the bytes `F` held** up to `cpu::prove`'s return. -/
theorem entry_held (hc : c = b.hold F) (G : HeldHyps PR C b F x R) :
    Eventually (step1 Host.exe) (Final C b x) ⟨c.m0, Host.addrOf c.k⟩ := by
  have he : EntryHyp c x R := by rw [hc]; exact G.held
  have hpl : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k := by rw [hc]; exact G.hp
  have hstart : StartSpec PR c.rt c.S (fun _ ↦ False) := by rw [hc]; exact G.hstart
  have hA := (entry_at he).toRel (rel := rtRel c.σ₀.own)
  refine At2.walk hpl hA wEntry ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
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
    (Qc := StartPostM PR c.rt c.S (fun _ ↦ False) c.σ₀ x)
    (hstart c.σ₀ x R c.buf c.cap) hpre rfl (σ := []) (res := []) (resM := resS) (p := 6)
    (lim := [(0, 0, frameSize)]) (clim := [(0, 48, 344), (2, 16, 32)]) (cp := [])
    (Rc := Rc c c.σ₀ (fun _ ↦ False) s1.data) (B := started) (P' := QStarted PR c x)
    (by heavy_decide) ?_) fun s2 h ↦ ?_
  · intro s2 hq
    obtain ⟨σ', ⟨hrp, hown'⟩, hdf2, hout2, hpost⟩ := hq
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
      hk1, hn2, hpost⟩
    -- The call's writes: the slot and the output's `length` and `fault_pc`.
    rcases h with h | h | h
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
  · rcases h with h | h
    · exact started_held hc G h
    · exact .done _ (.inr h)

/-- **`leanvm_prover_prove`'s machine proof with the bytes `F` held** up to `cpu::prove`'s return: `entry_spec`'s
conclusion, from the contracts of `start` and `cpu::prove` at the runtime that holds `F`. -/
theorem entry_held_spec (G : HeldHyps PR C b F x R) :
    Eventually (step1 Host.exe) (Final C b x) ⟨b.m0, Host.addrOf b.k⟩ :=
  entry_held (c := b.hold F) rfl G

/-- **From the entry to `prove_execution`'s, the bytes `F` are held**: `entry_held_spec` with `cpu::prove`'s contract
from `cpu_prove_hold`. The premise on `prove_execution` may use `HeldAt` at its entry. -/
theorem entry_execution_held {XR : ExecRepr Trace Block} {Sc k : Nat} (he : EntryHyp b x R) (hoff : ImageOff b F R)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hp' : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hstart : StartSpec PR (b.rt.hold F b.m0.dmem) b.S (fun _ ↦ False))
    (hex : ExecuteWithSpec PR C XR (b.rt.hold F b.m0.dmem) Sc x)
    (hpe : ProveExecutionHeld F b.m0.dmem PR C XR b.rt Sc x) (hmc : MemcpySpec Sc) (hfree : FreeSpec b.rt Sc)
    (hS : Sc + 1024 ≤ b.S) (hfree' : FreeSpec b.rt b.S) (hdrop : ProgramDropSpec PR b.rt b.S)
    (hmemcpy : MemcpySpec b.S) : Eventually (step1 Host.exe) (Final C b x) ⟨b.m0, Host.addrOf b.k⟩ :=
  entry_held_spec ⟨he, hoff, hp, hstart, cpu_prove_hold hp' hex hpe hmc hfree hS, hfree', hdrop, hmemcpy⟩

end

end

#guard_axioms entry_held_spec
#guard_axioms entry_execution_held

end ProverAsm.Contract.Prove
