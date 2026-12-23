module

public import ProverX64V3Clmul.Execute.WalkMem.Top
public import ProverX64V3Clmul.KeccakGkr.Blocks

/-!
# `walk::<Mem>`'s exits: freeing from the loop's frame (x86-64)

The error exit frees the taken parts block by block (`free`, through its GOT slot) from the loop's
RSP `R`; the write-back calls `drop_glue::<RowSet>` from there. Between two calls the code only
reads its frame, so the exits run in an environment (`Ctx.denv`) whose region `0` is the frame
(`Ctx.frameReg`, a slot `o` at `o + 8`, as `handlerS`), region `1` `free`'s GOT slot and then the
exit's own (a chunk's header), all read-only but the frame.

`Dropping c s X me d σ' m`: since the exit's state `me` (the loop in `s`, `On`), the machine at `m`
has RSP `R`, and memory changed only in the callees' stack below the frame (`Ctx.CS`) and in the
blocks `d` given back, the runtime in `σ'` with `d` erased from its live blocks.

- `Dropping.get_eq`, `Dropping.word`: memory the exit has not given back keeps its value;
- `Dropping.rtPre`: the runtime's precondition for a call from `R`;
- `Dropping.wf`, `Dropping.dmatch`: the environment and a symbolic state at `m`;
- `Dropping.free_leaf`: a walk's leaf that calls `free` on a live block of the loop's, the next of
  `d`, returns past the call in `Dropping` with the block given back.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr tableNew TableMem)
open ProverX64V3Clmul.Execute.SegRun (walkResBytes runBytes)
open ProverX64V3Clmul.KeccakGkr (Frame eraseAll InBlocks free_call toNat_sub_of_le scratchRet_iff
  scratch_iff not_inRange_of_apart' eraseAll_concat isNone_of_kept not_isNone_of_isSome)

@[expose] public section

/-! ## The environment -/

/-- The callees' stack below the loop's frame, with the calls' return slot. -/
def Ctx.CS (c : Ctx) (p : BitVec 64) : Prop := InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p

/-- **The exits' environment** at `m`: the frame, `free`'s GOT slot, then `ex`; all but the frame
read-only; `ret` the return address of the walk's calls. -/
def Ctx.denv [Kraken.Labels] (c : Ctx) (m : MachineData) (ex : List Region) (ret : BitVec 64) : Env :=
  { Env.ofMachine m (c.frameReg :: (gotAddr "free", 8) :: ex) (ret := ret) with roRegions := [1, 2] }

/-- **An exit's symbolic state**: the frame and `free`'s GOT slot, RSP `R` (`.ptr 0 8`), the words
`ws` of the frame. -/
def dropS (ws : List Write := []) : SState :=
  { initRo [1, 2] [frameBytes, 8] [(.rsp, .ptr 0 8)] [(gotLabel "free", 1)] with known := ws }

/-- **At a chunks' loop's head**: also a chunk's header (16 bytes: capacity, pointer) at
`R15 - 8`. -/
def chunkS : SState :=
  initRo [1, 2] [frameBytes, 8, 16] [(.rsp, .ptr 0 8), (.r15, .ptr 2 8)] [(gotLabel "free", 1)]

/-- **What an exit writes itself**: frame bytes below the saved registers, the result, the `Run`. -/
def Ctx.ExitW (c : Ctx) (p : BitVec 64) : Prop :=
  (InRange c.frameReg.1 c.frameReg.2 p ∧ p.toNat < c.R.toNat + 2632) ∨
    InRange c.res walkResBytes p ∨ InRange c.ra runBytes p

/-- **The exit's run from its state `me`**, the blocks `d` given back, its own writes `X`. -/
structure Dropping [Kraken.Labels] (c : Ctx) (s : LS) (X : BitVec 64 → Prop) (me : MachineData)
    (d : List Region) (σ' : RtState) (m : MachineData) : Prop where
  rsp : rspOf m = c.R
  df : m.df = false
  frame : Frame c.rt s.σ σ' (fun p ↦ c.CS p ∨ X p) (InBlocks d) me m
  live : σ'.live = eraseAll d s.σ.live
  xw : ∀ p, X p → c.ExitW p

end

/-! ## Addresses around the frame -/

public section
variable [Host] {c : Ctx} {s : LS} {L : Nat} {me m : MachineData}

/-- The numbers of `R` and the stack below it. -/
theorem On.R_bounds (h : On c s L me) :
    c.S + 8 ≤ c.R.toNat ∧ c.R.toNat + 8 ≤ 2 ^ 64 := by
  have := h.rt.1
  unfold StackOk at this
  rw [h.rsp] at this
  exact ⟨this.1, this.2.1⟩

/-- The callees' stack, as numbers. -/
theorem On.cs_iff (h : On c s L me) {p : BitVec 64} :
    c.CS p ↔ c.R.toNat - (c.S + 8) ≤ p.toNat ∧ p.toNat < c.R.toNat := by
  obtain ⟨h1, h2⟩ := h.R_bounds
  unfold Ctx.CS
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_sub_of_le h1]; omega), toNat_sub_of_le h1]
  omega

/-- The frame, as numbers: from `R - 8`, `frameBytes`. -/
theorem On.frame_iff (h : On c s L me) {p : BitVec 64} :
    InRange c.frameReg.1 c.frameReg.2 p ↔
      c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat - 8 + frameBytes := by
  have hnw := h.frame_noWrap
  obtain ⟨h1, h2⟩ := h.R_bounds
  have e : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) (by omega)
  show InRange (c.R - 8#64) frameBytes p ↔ _
  unfold NoWrap at hnw
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, e]

/-- The callees' stack lies in the stack of a call from `R`. -/
theorem On.cs_scratch (h : On c s L me) {p : BitVec 64} (hp : c.CS p) : scratchRet me (c.S + 8) p := by
  unfold scratchRet
  rw [h.rsp]
  exact inRange_mono (n := c.S + 8) (by omega) hp

/-- A byte of a block of the loop's is off the stack of a call from `R`. -/
theorem On.block_off (h : On c s L me) {b : Region} (hb : b ∈ s.blocks) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : ¬ scratchRet me (c.S + 8) p := by
  intro hs
  obtain ⟨h1, h2⟩ := h.R_bounds
  unfold scratchRet at hs
  rw [h.rsp] at hs
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_sub_of_le h1]; omega),
    toNat_sub_of_le h1] at hs
  have hbr : b ∈ s.regions c := List.mem_append_right _ hb
  have hnw : NoWrap b.1 b.2 := h.held.disj.1 b hbr
  by_cases hq : p.toNat < c.R.toNat
  · have hcs : c.CS p := h.cs_iff.mpr ⟨by omega, hq⟩
    have hap := h.held.stack.1 b (List.mem_append_left _ hb)
    have hnw' : NoWrap (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := by
      unfold NoWrap; rw [toNat_sub_of_le h1]; omega
    exact not_inRange_of_apart' hnw hnw' hap hp hcs
  · have hf : InRange c.frameReg.1 c.frameReg.2 p :=
      h.frame_iff.mpr ⟨by omega, by unfold frameBytes walkFrame; omega⟩
    exact h.held.frame_not_block hf ⟨b, hb, hp⟩

/-- A byte of the frame at or above `R` is not the callees' stack. -/
theorem On.frame_not_cs (h : On c s L me) {p : BitVec 64} (hp : c.R.toNat ≤ p.toNat) : ¬ c.CS p :=
  fun hc ↦ by have := (h.cs_iff.mp hc).2; omega

end

/-! ## The exit's run -/

public section
variable [Host] {c : Ctx} {s : LS} {L : Nat} {me m : MachineData} {d : List Region} {σ' : RtState}
  {X : BitVec 64 → Prop}

/-- **No run yet.** -/
theorem On.dropping (h : On c s L me) : Dropping c s (fun _ ↦ False) me [] s.σ me :=
  ⟨h.rsp, h.df, ProverX64V3Clmul.KeccakGkr.Frame.refl h.rt, rfl, fun _ h ↦ h.elim⟩

/-- **Memory not given back keeps its value**: a byte the runtime did not own, off the callees'
stack, the exit's writes and the blocks given back. -/
theorem Dropping.get_eq (D : Dropping c s X me d σ' m) {p : BitVec 64} (ho : ¬ s.σ.own p)
    (hc : ¬ c.CS p) (hX : ¬ X p) (hb : ¬ InBlocks d p) (hm : (me.dmem.get? p).isSome) :
    m.dmem.get? p = me.dmem.get? p :=
  D.frame.get_eq ho (fun h ↦ h.elim hc hX) hb hm

/-- **The runtime's precondition for a call from `R`**, the blocks given back the loop's. -/
theorem Dropping.rtPre (D : Dropping c s X me d σ' m) (h : On c s L me) (hd : ∀ b ∈ d, b ∈ s.blocks) :
    RtPre c.rt (c.S + 8) σ' m :=
  ProverX64V3Clmul.KeccakGkr.RtPre.of_frame h.rt D.frame (D.rsp.trans h.rsp.symm) le_rfl
    fun _ ⟨b, hb, hp⟩ ↦ h.block_off (hd b hb) hp

end

/-! ## The environment at a state of the exit's run -/

public section
variable [Host] {c : Ctx} {s : LS} {L : Nat} {me m : MachineData} {d : List Region} {σ' : RtState}
  {X : BitVec 64 → Prop}

/-- `free`'s GOT slot holds its address. -/
theorem Dropping.got (D : Dropping c s X me d σ' m) :
    WordAt m.dmem (gotAddr "free") 8 (Kraken.label! "free").toBitVec.toNat ∧
      NoWrap (gotAddr "free") 8 :=
  let h := D.frame.2.2.2.2.2.1 "free" (by decide)
  ⟨h.1, h.2.1⟩

/-- `free`'s GOT slot is apart from the frame. -/
theorem Dropping.got_frame (D : Dropping c s X me d σ' m) (h : On c s L me) :
    Apart (gotAddr "free") 8 c.frameReg.1 c.frameReg.2 :=
  apart_of_forall D.got.2 h.frame_noWrap (by decide) (by unfold Ctx.frameReg; omega) fun j hj ↦
    h.held.got c.frameReg (List.mem_append_left _ List.mem_cons_self) "free" (by decide) j hj

/-- The frame is data memory at `m`. -/
theorem Dropping.frame_mapped (D : Dropping c s X me d σ' m) (h : On c s L me) :
    Mapped m.dmem c.frameReg.1 c.frameReg.2 :=
  fun i hi ↦ D.frame.1 _ (h.held.mapped c.frameReg List.mem_cons_self i hi)

/-- **The exit's environment is well formed**, its extra regions (at most one) data memory, not
wrapping around, apart from the frame. -/
theorem Dropping.wf (D : Dropping c s X me d σ' m) (h : On c s L me) {ex : List Region}
    {ret : BitVec 64} (hlen : ex.length ≤ 1)
    (hex : ∀ e ∈ ex, Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2 ∧
      Apart c.frameReg.1 c.frameReg.2 e.1 e.2) :
    (c.denv m ex ret).WFRo := by
  refine Env.wf_of_ro (allOf_forall fun e he ↦ ?_) fun r r' b b' n n' hro hne hb hb' ↦ ?_
  · change e ∈ c.frameReg :: (gotAddr "free", 8) :: ex at he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨D.frame_mapped h, h.frame_noWrap⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨D.got.1.1, D.got.2⟩
    · exact ⟨(hex e he).1, (hex e he).2.1⟩
  · change (c.frameReg :: (gotAddr "free", 8) :: ex)[r]? = some (b, n) at hb
    change (c.frameReg :: (gotAddr "free", 8) :: ex)[r']? = some (b', n') at hb'
    change r ∉ [1, 2] at hro
    rcases r with _ | _ | _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      rcases r' with _ | _ | r'
      · exact absurd rfl hne
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        have := ProverX64V3Clmul.KeccakGkr.apart_symm (D.got_frame h)
        rw [hb] at this
        exact this
      · simp only [List.getElem?_cons_succ] at hb'
        have he := (hex _ (List.mem_of_getElem? hb')).2.2
        rw [hb] at he
        exact he
    · simp at hro
    · simp at hro
    · simp only [List.getElem?_cons_succ] at hb
      rw [List.getElem?_eq_none (by omega)] at hb
      cases hb

omit [Host] in
/-- `R - 8 + 8 = R`. -/
theorem R_sub_add (c : Ctx) : c.R - 8#64 + BitVec.ofInt 64 8 = c.R := by
  rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]

/-- **The exit's state at `m`** (`dropS`), given the frame's words `ws`. -/
theorem Dropping.dmatch (D : Dropping c s X me d σ' m) {ret : BitVec 64} {ws : List Write}
    (hws : ∀ w ∈ ws, ∀ i < w.n,
      m.dmem.get? ((c.denv m [] ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (c.denv m [] ret)) i)) :
    Match (c.denv m [] ret) (dropS ws) m :=
  { match_ofMachine_ro (m := m) (vars := fun _ ↦ 0) (ret := ret) (ro := [1, 2])
      (sregions := [frameBytes, 8]) (bounds := []) (aliases := [])
      (known := [(.rsp, .ptr 0 8)]) (labels := [(gotLabel "free", 1)])
      (regionsOk_snd [c.frameReg, (gotAddr "free", 8)])
      ⟨(D.rsp.trans (R_sub_add c).symm).trans
        (by show _ = (c.denv m [] ret).base 0 + BitVec.ofInt 64 8; rfl), trivial⟩
      ⟨rfl, trivial⟩ trivial trivial with known := hws }

/-- **At a chunks' loop's head** (`chunkS`): R15 eight past the chunk's header `hdr`. -/
theorem Dropping.cmatch (D : Dropping c s X me d σ' m) {ret hdr : BitVec 64}
    (hr15 : reg m .r15 = hdr + 8#64) :
    Match (c.denv m [(hdr, 16)] ret) chunkS m :=
  match_ofMachine_ro (m := m) (vars := fun _ ↦ 0) (ret := ret) (ro := [1, 2])
    (sregions := [frameBytes, 8, 16]) (bounds := []) (aliases := [])
    (known := [(.rsp, .ptr 0 8), (.r15, .ptr 2 8)]) (labels := [(gotLabel "free", 1)]) (regionsOk_snd [c.frameReg, (gotAddr "free", 8), (hdr, 16)])
    ⟨(D.rsp.trans (R_sub_add c).symm).trans
      (by show _ = (c.denv m [(hdr, 16)] ret).base 0 + BitVec.ofInt 64 8; rfl),
      hr15.trans (by show _ = (c.denv m [(hdr, 16)] ret).base 2 + BitVec.ofInt 64 8; rfl), trivial⟩
    ⟨rfl, trivial⟩ trivial trivial

/-! ## A call of `free` -/

/-- **A walk's leaf that calls `free`** through its GOT slot, its only write the call's return
address, RDI a live block of the loop's: `free` takes it back and returns past the call, RSP `R`,
the callee-saved registers as at the leaf, in `Dropping` with the block given back. -/
theorem Dropping.free_leaf (hfree : FreeSpec c.rt c.S) (h : On c s L me)
    (D : Dropping c s X me d σ' m) (hd : ∀ x ∈ d, x ∈ s.blocks) {ex : List Region} {ret : BitVec 64}
    (hwf : (c.denv m ex ret).WFRo) {lf : Leaf} {k i : Nat} {st : MachineState}
    (hl : lf.Holds (c.denv m ex ret) k st) (hstop : lf.stop = .callAt (.load 1 0 8) i)
    (hmem : lf.S.mem = [⟨0, 0, 8, .retAddr⟩]) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    {x : Sym} (hrdi : lf.S.reg .rdi = some x) {b : Region}
    (hx : x.eval (c.denv m ex ret) = b.1) (hlive : b ∈ σ'.live)
    {R : MachineState → Prop}
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + i) → Dropping c s X me (d ++ [b]) σ'' st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hm, -, hpc⟩ := hl
  rw [hstop] at hpc
  obtain ⟨hR1, hR2⟩ := h.R_bounds
  have hb0 : (c.denv m ex ret).base 0 = c.R - 8#64 := Env.base_eq rfl
  have hrsp1 : rspOf st.data = c.R - 8#64 := by
    show st.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (c.denv m ex ret).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi1 : reg st.data .rdi = b.1 := (hm.regs .rdi _ hrdi).trans hx
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) (by omega)
  have hso : SameOutside m.dmem st.data.dmem (InRange (c.R - 8#64) 8) := fun q hq ↦
    hm.get?_mem0_ro hwf fun ⟨w, hw, b', sz, hb', h1, h2⟩ ↦ hq (by
      rw [hmem, List.mem_singleton] at hw
      subst hw
      change (c.frameReg :: (gotAddr "free", 8) :: ex)[0]? = some (b', sz) at hb'
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb'
      have hb1 : b' = c.R - 8#64 := (congrArg Prod.fst hb').symm
      subst hb1
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hR8]; omega), hR8]
      change (c.R - 8#64).toNat + 0 ≤ q.toNat at h1
      change q.toNat < (c.R - 8#64).toNat + 0 + 8 at h2
      omega)
  have hpre : RtPre c.rt (c.S + 8) σ' m := D.rtPre h hd
  have hk : Kept m.dmem st.data.dmem := hm.kept_ro hwf
  have hpre2 : RtPre c.rt c.S σ' st.data :=
    ProverX64V3Clmul.Runtime.RtPre.of_push (j := 8) hpre (by rw [hrsp1, D.rsp]) hk
      (by rw [D.rsp]; exact hso)
  have hf1 : Frame c.rt σ' σ' (InRange (c.R - 8#64) 8) (fun _ ↦ False) m st.data :=
    ProverX64V3Clmul.KeccakGkr.Frame.of_writes hpre hk hso fun q hq ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hR8]; omega), hR8] at hq
      rw [scratchRet_iff (by rw [D.rsp]; omega) (by rw [D.rsp]; omega), D.rsp]
      omega
  have hgot : (Sym.load 1 0 8).eval (c.denv m ex ret) = (Kraken.label! "free").toBitVec := by
    show (c.denv m ex ret).load 1 0 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, show (c.denv m ex ret).base 1 = gotAddr "free" from
      Env.base_eq rfl, show (c.denv m ex ret).mem0 = m.dmem from rfl,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, D.got.1.2]
    simp
  have hpcf : st.pc = Kraken.label! "free" := by rw [hpc.1, hgot]; simp
  refine free_call (n := b.2) hfree hpcf hpre2 (hm.df.trans D.df) (by rw [hrdi1]; exact hlive)
    fun st' σ'' hpc' hrsp' hsv hdf' hf hl' ↦ cont st' σ'' (hpc'.trans hpc.2) ⟨?_, hdf', ?_, ?_, D.xw⟩ hsv.1
  · rw [hrsp', hrsp1]
    exact BitVec.sub_add_cancel _ _
  · refine (D.frame.trans (hf1.trans hf)).mono (fun q hq ↦ ?_) fun q hq ↦ ?_
    · rcases hq with hq | hq | hq
      · exact hq
      · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hR8]; omega), hR8] at hq
        exact .inl (h.cs_iff.mpr (by omega))
      · rw [scratch_iff (by rw [hrsp1, hR8]; omega), hrsp1, hR8] at hq
        exact .inl (h.cs_iff.mpr (by omega))
    · rcases hq with hq | hq | hq
      · exact ProverX64V3Clmul.KeccakGkr.InBlocks.concat (.inl hq)
      · exact hq.elim
      · rw [hrdi1] at hq
        exact ProverX64V3Clmul.KeccakGkr.InBlocks.concat (.inr hq)
  · rw [hl', hrdi1, D.live, eraseAll_concat]

end

/-! ## Memory along the exit's run -/

public section
variable [Host] {c : Ctx} {s : LS} {L : Nat} {me m : MachineData} {d : List Region} {σ' : RtState}
  {X : BitVec 64 → Prop}

/-- **The exit's run at another machine** of the same memory, RSP and direction flag. -/
theorem Dropping.congr (D : Dropping c s X me d σ' m) {m' : MachineData} (hd : m'.dmem = m.dmem)
    (hr : rspOf m' = rspOf m) (hdf : m'.df = m.df) : Dropping c s X me d σ' m' :=
  ⟨hr.trans D.rsp, hdf.trans D.df, D.frame.congr hd, D.live, D.xw⟩

/-- A byte of a block of the loop's is in no other block of the loop's. -/
theorem On.not_other (h : On c s L me) {b x : Region} (hb : b ∈ s.blocks) (hx : x ∈ s.blocks)
    (hne : x ≠ b) {p : BitVec 64} (hp : InRange b.1 b.2 p) : ¬ InRange x.1 x.2 p := by
  have hd := h.held.disj
  have hpw := List.Pairwise.sublist (List.sublist_append_right c.fixedRegs s.blocks) hd.2
  have hnb : NoWrap b.1 b.2 := hd.1 b (List.mem_append_right _ hb)
  have hnx : NoWrap x.1 x.2 := hd.1 x (List.mem_append_right _ hx)
  exact not_inRange_of_apart' hnb hnx
    (ProverX64V3Clmul.KeccakGkr.apart_of_pairwise hpw hb hx (Ne.symm hne)) hp

omit [Host] in
/-- An exit's write is in a fixed region. -/
theorem Ctx.exitW_fixed {p : BitVec 64} (h : c.ExitW p) : InRegions c.fixedRegs p := by
  rcases h with ⟨h, -⟩ | h | h
  · exact ⟨c.frameReg, by simp [Ctx.fixedRegs], h⟩
  · exact ⟨(c.res, walkResBytes), by simp [Ctx.fixedRegs], h⟩
  · exact ⟨(c.ra, runBytes), by simp [Ctx.fixedRegs], h⟩

/-- **A range apart from the frame, the result and the `Run`** has no byte an exit writes. -/
theorem On.not_exitW (h : On c s L me) {b : BitVec 64} {n : Nat} (hnw : NoWrap b n)
    (h0 : Apart b n c.frameReg.1 c.frameReg.2) (h1 : Apart b n c.res walkResBytes)
    (h3 : Apart b n c.ra runBytes) {p : BitVec 64} (hp : InRange b n p) : ¬ c.ExitW p := by
  rintro (⟨hf, -⟩ | hf | hf)
  · exact not_inRange_of_apart' hnw (h.fixed_noWrap (r := c.frameReg) (by simp [Ctx.fixedRegs]))
      h0 hp hf
  · exact not_inRange_of_apart' hnw (h.fixed_noWrap (r := (c.res, walkResBytes))
      (by simp [Ctx.fixedRegs])) h1 hp hf
  · exact not_inRange_of_apart' hnw (h.fixed_noWrap (r := (c.ra, runBytes))
      (by simp [Ctx.fixedRegs])) h3 hp hf

/-- A byte of a block of the loop's is none an exit writes. -/
theorem On.block_not_exitW (h : On c s L me) {b : Region} (hb : b ∈ s.blocks) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : ¬ c.ExitW p := fun hx ↦
  let ⟨_, hr, hpr⟩ := c.exitW_fixed hx
  h.held.fixed_not_block hr hpr ⟨b, hb, hp⟩

/-- **A frame byte of the saved registers or the return address** is none an exit writes. -/
theorem On.high_not_exitW (h : On c s L me) {p : BitVec 64}
    (hp : InRange c.frameReg.1 c.frameReg.2 p) (hR : c.R.toNat + 2632 ≤ p.toNat) : ¬ c.ExitW p := by
  rintro (⟨-, hlt⟩ | hf | hf)
  · omega
  · exact not_inRange_of_apart' h.frame_noWrap (h.fixed_noWrap (r := (c.res, walkResBytes))
      (by simp [Ctx.fixedRegs])) (h.fixed_apart (i := 0) (j := 1) (by decide) rfl rfl) hp hf
  · exact not_inRange_of_apart' h.frame_noWrap (h.fixed_noWrap (r := (c.ra, runBytes))
      (by simp [Ctx.fixedRegs])) (h.fixed_apart (i := 0) (j := 3) (by decide) rfl rfl) hp hf

/-- **A frame byte at or above `R` the exit has not written** keeps its value along the exit's
run. -/
theorem Dropping.frame_eq (D : Dropping c s X me d σ' m) (h : On c s L me) (hd : ∀ x ∈ d, x ∈ s.blocks)
    {p : BitVec 64} (hp : InRange c.frameReg.1 c.frameReg.2 p) (hR : c.R.toNat ≤ p.toNat)
    (hX : ¬ X p) : m.dmem.get? p = me.dmem.get? p := by
  obtain ⟨hm, ho⟩ := h.held.frame_mapped hp
  exact D.get_eq ho (h.frame_not_cs hR) hX
    (fun ⟨x, hx, hpx⟩ ↦ h.held.frame_not_block hp ⟨x, hd x hx, hpx⟩) hm

/-- **A slot's byte**, as a number, in the frame. -/
theorem On.slot_byte (h : On c s L me) {o i : Nat} (hoi : o + i < 2688) :
    (c.slot o + BitVec.ofNat 64 i).toNat = c.R.toNat + (o + i) ∧
      InRange c.frameReg.1 c.frameReg.2 (c.slot o + BitVec.ofNat 64 i) := by
  obtain ⟨hR1, -⟩ := h.R_bounds
  have hnw : (c.R - 8#64).toNat + frameBytes ≤ 2 ^ 64 := h.frame_noWrap
  have hF : frameBytes = 2696 := rfl
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) (by omega)
  have ht : (c.slot o + BitVec.ofNat 64 i).toNat = c.R.toNat + (o + i) := by
    unfold Ctx.slot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]
  refine ⟨ht, ?_⟩
  show InRange (c.R - 8#64) frameBytes _
  rw [ProverX64V3Clmul.KeccakGkr.inRange_num hR8 (by omega), ht]
  omega

/-- **A slot's word** keeps its value along the exit's run. -/
theorem Dropping.slot (D : Dropping c s X me d σ' m) (h : On c s L me) (hd : ∀ x ∈ d, x ∈ s.blocks)
    {o n v : Nat} (hon : o + n ≤ 2688) (hw : WordAt me.dmem (c.slot o) n v)
    (hX : ∀ i < n, ¬ X (c.slot o + BitVec.ofNat 64 i)) :
    WordAt m.dmem (c.slot o) n v := by
  refine hw.of_agree fun i hi ↦ ?_
  obtain ⟨ht, hf⟩ := h.slot_byte (o := o) (i := i) (by omega)
  exact D.frame_eq h hd hf (by rw [ht]; omega) (hX i hi)

/-- **A byte of a block of the loop's not given back** keeps its value along the exit's run. -/
theorem Dropping.block_eq (D : Dropping c s X me d σ' m) (h : On c s L me) (hd : ∀ x ∈ d, x ∈ s.blocks)
    {b : Region} (hb : b ∈ s.blocks) (hbd : b ∉ d) {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    m.dmem.get? p = me.dmem.get? p := by
  have hbr : b ∈ s.regions c := List.mem_append_right _ hb
  refine D.get_eq (h.held.notOwned p ⟨b, hbr, hp⟩) (fun hc ↦ ?_)
    (fun hx ↦ h.block_not_exitW hb hp (D.xw p hx))
    (fun ⟨x, hx, hpx⟩ ↦ h.not_other hb (hd x hx) (fun e ↦ hbd (e ▸ hx)) hp hpx) ?_
  · have hnw : NoWrap b.1 b.2 := h.held.disj.1 b hbr
    obtain ⟨hR1, -⟩ := h.R_bounds
    have hnw' : NoWrap (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := by
      unfold NoWrap; rw [toNat_sub_of_le hR1]; omega
    exact not_inRange_of_apart' hnw hnw' (h.held.stack.1 b (List.mem_append_left _ hb)) hp hc
  · obtain ⟨-, hmap, -⟩ := h.held.live b hb
    have := hmap _ hp
    rwa [ProverX64V3Clmul.Execute.SegWalk.base_off] at this

/-! ## Loads in the exits' environment -/

omit [Host] in
/-- A frame slot's word, as the exit walk's load from region 0. -/
theorem denv_load_slot [Kraken.Labels] {m : MachineData} {ex : List Region} {ret : BitVec 64}
    {o n v : Nat} (h : WordAt m.dmem (c.slot o) n v) :
    (Sym.load 0 (o + 8) n).eval (c.denv m ex ret) = BitVec.ofNat 64 v := by
  show (c.denv m ex ret).load 0 (o + 8) n = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf,
    show (c.denv m ex ret).base 0 = c.R - 8#64 from Env.base_eq rfl, ← h.2]
  congr 2
  simpa using (c.slot_add o 0).symm

omit [Host] in
/-- A word of region `r` (base `b`), as the exit walk's load. -/
theorem denv_load [Kraken.Labels] {m : MachineData} {ex : List Region} {ret : BitVec 64}
    {r : Nat} {b : BitVec 64} (hb : (c.denv m ex ret).base r = b) {o n v : Nat}
    (h : WordAt m.dmem (b + BitVec.ofNat 64 o) n v) :
    (Sym.load r o n).eval (c.denv m ex ret) = BitVec.ofNat 64 v := by
  show (c.denv m ex ret).load r o n = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, ← h.2]
  rfl

omit [Host] in
/-- The digits of a little-endian number below `256 ^ n`. -/
theorem sum_digits_lt (f : Nat → Nat) (hf : ∀ i, f i < 256) :
    ∀ n, ((List.range n).map fun i ↦ f i * 256 ^ i).sum < 256 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      pow_succ]
    have h1 := sum_digits_lt f hf n
    have h2 : f n * 256 ^ n ≤ 255 * 256 ^ n := Nat.mul_le_mul_right _ (by have := hf n; omega)
    omega

omit [Host] in
theorem ends_wordOf8_lt (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 := by
  have := sum_digits_lt (fun i ↦ ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat)
    (fun i ↦ UInt8.toNat_lt _) 8
  unfold wordOf
  simpa using this

omit [Host] in
/-- **The return address's word**, mapped. -/
theorem wordAt_retOf [Kraken.Labels] {m : MachineData} (hm : Mapped m.dmem (rspOf m) 8) :
    WordAt m.dmem (rspOf m) 8 (retOf m).toBitVec.toNat := by
  refine ⟨hm, ?_⟩
  have hb : (Env.ofMachine m [(rspOf m, 8)]).base 0 = rspOf m := Env.base_eq rfl
  have hr : (retOf m).toBitVec = (Env.ofMachine m [(rspOf m, 8)]).load 0 0 8 := by
    unfold retOf
    rw [loadInt_of_get? _ _ 8 (fun i ↦ (m.dmem.get? (rspOf m + BitVec.ofNat 64 i)).getD 0)
      (fun i hi ↦ by obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i hi); rw [hy]; rfl)]
    unfold Env.load
    rw [hb]
    simp only [Option.getD_some, Nat.zero_add]
    rfl
  rw [hr, ProverX64V3Clmul.Pool.load_eq_wordOf, hb, BitVec.toNat_ofNat,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
    Nat.mod_eq_of_lt (ends_wordOf8_lt _ _)]
  rfl

end

/-! ## The blocks -/

public section

/-- Giving back blocks leaves a sublist. -/
theorem eraseAll_sublist : ∀ (ds l : List Region), List.Sublist (eraseAll ds l) l
  | [], _ => List.Sublist.refl _
  | x :: ds, l => (eraseAll_sublist ds (l.erase x)).trans List.erase_sublist

/-- After giving back `ds` in turn, a block of `ds` is no longer live, if it was live at most once. -/
theorem not_mem_eraseAll {b : Region} : ∀ {ds l : List Region}, l.count b ≤ 1 → b ∈ ds →
    b ∉ eraseAll ds l
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: ds, l, hc, h => by
    change b ∉ eraseAll ds (l.erase x)
    have hc' : (l.erase x).count b ≤ 1 :=
      le_trans ((List.erase_sublist (l := l) (a := x)).count_le b) hc
    by_cases hx : b = x
    · subst hx
      have h0 : (l.erase b).count b = 0 := by
        rw [List.count_erase_self]; omega
      intro hm
      have := (eraseAll_sublist ds (l.erase b)).count_le b
      have h1 := List.count_pos_iff.mpr hm
      omega
    · exact not_mem_eraseAll hc' ((List.mem_cons.mp h).resolve_left hx)

/-- A block of positive size in a list pairwise apart is there at most once. -/
theorem count_le_one {l : List Region} (hl : l.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2) {b : Region}
    (hb : 0 < b.2) : l.count b ≤ 1 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.pairwise_cons] at hl
    by_cases hy : y = b
    · subst hy
      have h0 : l.count y = 0 := List.count_eq_zero.mpr fun hm ↦ by
        have := hl.1 y hm; unfold Apart at this; omega
      simp [h0]
    · simpa [List.count_cons, hy] using ih hl.2

/-- **The live blocks after giving back `ds`**: the others. -/
theorem mem_eraseAll_iff {l ds : List Region} (hl : l.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2)
    (hpos : ∀ x ∈ ds, 0 < x.2) {b : Region} : b ∈ eraseAll ds l ↔ b ∈ l ∧ b ∉ ds := by
  constructor
  · intro h
    exact ⟨(eraseAll_sublist ds l).subset h,
      fun hb ↦ not_mem_eraseAll (count_le_one hl (hpos b hb)) hb h⟩
  · exact fun ⟨h1, h2⟩ ↦ ProverX64V3Clmul.KeccakGkr.mem_eraseAll h1 h2

/-- The loop's blocks are distinct. -/
theorem Held.nodup [Host] {c : Ctx} {s : LS} {d : DataMem} (h : Held c s d) : s.blocks.Nodup := by
  have hpw := List.Pairwise.sublist (List.sublist_append_right c.fixedRegs s.blocks) h.disj.2
  have hpw' : s.blocks.Pairwise fun x y ↦ (0 < x.2 ∧ Apart x.1 x.2 y.1 y.2) :=
    List.Pairwise.imp_of_mem (fun hx _ hap ↦ ⟨h.pos _ hx, hap⟩) hpw
  refine hpw'.imp fun ⟨hp, hap⟩ e ↦ ?_
  subst e
  unfold Apart at hap
  omega

end

/-! ## The walk's end -/

public section
variable [Host] {c : Ctx} {a : Start} {s : LS} {L : Nat} {eb : List Region} {me m : MachineData}
  {ds : List Region} {σ' : RtState}
  {X : BitVec 64 → Prop}

/-- A live block of the start's, not among its objects' blocks, is none of the loop's blocks. -/
theorem Acc.not_old (h : Acc c a s eb me) (hon : On c s L me) {b : Region} (hbl : b ∈ a.σ0.live)
    (hb0 : b ∉ a.bl0) (hb : b ∈ s.blocks) : False := by
  have hla0 := h.start.1
  have hbl0 := h.start.2.1
  have hpos := hon.held.pos b hb
  have h0 : InRange b.1 b.2 b.1 := by
    show (b.1 - b.1).toNat < b.2
    rw [BitVec.sub_self]; exact hpos
  rcases h.src b (by simp [heldBlocks, hb]) with h' | ho
  · exact hb0 h'
  have := (ho 0 hpos).1
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  rcases this with ho' | hu | ⟨c', hc, hin⟩
  · exact hla0.1 b hbl 0 hpos (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
  · have := (hla0.2.2 b hbl).1 0 hpos
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact not_isNone_of_isSome this hu
  · have hne : b ≠ c' := fun e ↦ hb0 (e ▸ hc)
    exact not_inRange_of_apart' (hla0.2.2 b hbl).2.1 (hbl0 c' hc).2.2
      (ProverX64V3Clmul.KeccakGkr.apart_of_pairwise hla0.2.1 hbl (hbl0 c' hc).1 hne) h0 hin

/-- `TABLE`'s new blocks are none of the loop's. -/
theorem On.tableNew_not_block (hon : On c s L me) {tb0 : Option GPowHdr} {b : Region}
    (hbt : b ∈ tableNew tb0 s.tb) (hb : b ∈ s.blocks) : False := by
  obtain ⟨-, x, hx, hbx⟩ := ProverX64V3Clmul.Execute.SegWalk.mem_tableNew hbt
  have hap := (hon.held.offTable b (List.mem_append_right _ hb)).2 x hx b hbx
  have := hon.held.pos b hb
  unfold Apart at hap
  omega

/-- **The return address's bytes** at the end are the entry's. -/
theorem ret_bytes (hon : On c s L me) (acc : Acc c a s eb me) (D : Dropping c s X me ds σ' m)
    (hds : ∀ x ∈ ds, x ∈ s.blocks) {mf : MachineData} (hd : mf.dmem = m.dmem) {i : Nat}
    (hi : i < 8) :
    mf.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 i) = c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 i) := by
  obtain ⟨hN, hT, hmap⟩ := acc.start.2.2.1
  have hs : c.slot 2680 = rspOf c.m0 := by
    unfold Ctx.slot Ctx.R
    exact BitVec.sub_add_cancel _ _
  have hw := D.slot hon hds (by omega) hon.slots.2.2.2.2.2.2.2.2 fun j hj hx ↦ by
    obtain ⟨ht, hf⟩ := hon.slot_byte (o := 2680) (i := j) (by omega)
    exact hon.high_not_exitW hf (by rw [ht]; omega) (D.xw _ hx)
  rw [hs, ← hd] at hw
  have hm0 : Mapped c.m0.dmem (rspOf c.m0) 8 := fun j hj ↦ by
    have := hmap (c.S + walkFrame + j) (by omega)
    rwa [show rspOf c.m0 - BitVec.ofNat 64 (c.S + walkFrame) + BitVec.ofNat 64 (c.S + walkFrame + j) =
      rspOf c.m0 + BitVec.ofNat 64 j by
        rw [BitVec.ofNat_add (c.S + walkFrame) j, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
  rw [ProverX64V3Clmul.Hints.get?_of_wordAt hw hi,
    ProverX64V3Clmul.Hints.get?_of_wordAt (wordAt_retOf hm0) hi]

/-- **The walk's end**: the runtime's `RtPost` from the entry, what it owns, the live blocks (the
loop's but those given back `ds`, which are `bl'`; the error's; `TABLE`'s new ones), each handed
out or the start's. -/
theorem ends_post (hon : On c s L me) (acc : Acc c a s eb me) (D : Dropping c s X me ds σ' m)
    (hds : ∀ x ∈ ds, x ∈ s.blocks) {mf : MachineData} (hd : mf.dmem = m.dmem)
    (hsv : ∀ r, calleeSaved r = true → mf.regs.get64 r = c.m0.regs.get64 r)
    (heb : ∀ b ∈ eb, b ∉ s.blocks) {bl' : List Region} (hbl : ∀ b, b ∈ bl' ↔ b ∈ s.blocks ∧ b ∉ ds) :
    RtPost c.rt (c.S + walkFrame) a.σ0 σ' (fun p ↦ WalkW c.m0 a.bl0 p ∨ TableMem s.tb p) c.m0 mf ∧
    (∀ p, σ'.own p → a.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions a.bl0 p) ∧
    LiveSwap a.σ0 σ' a.bl0 (bl' ++ eb ++ tableNew a.tb0 s.tb) ∧
    (∀ b ∈ bl' ++ eb ++ tableNew a.tb0 s.tb,
      b ∈ a.bl0 ∨ Handed (c.S + walkFrame) a.σ0 σ' (InRegions a.bl0) c.m0 mf b.1 b.2) := by
  have hheld : ∀ {b : Region}, b ∈ s.blocks → b ∈ heldBlocks a s eb := fun hb ↦ by
    simp [heldBlocks, hb]
  have F0 := (ProverX64V3Clmul.KeccakGkr.Frame.trans acc.frame D.frame).mono
    (W' := fun p ↦ (InRegions c.fixedRegs p ∨ TableMem s.tb p ∨
      InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p) ∨ c.CS p)
    (fun p hp ↦ by
      rcases hp with hp | hp | hx
      · exact .inl hp
      · exact .inr hp
      · exact .inl (.inl (c.exitW_fixed (D.xw p hx)))) fun _ h ↦ h
  have F1 := frame_absorb (G := InRegions a.bl0) (G' := InBlocks ds) F0
    fun p ⟨x, hx, hp⟩ ↦ acc.byte (hheld (hds x hx)) hp
  have F2 := F1.congr hd
  obtain ⟨hN, hT, -⟩ := acc.start.2.2.1
  have hw : walkFrame = 2688 := rfl
  have hR : c.R.toNat = (rspOf c.m0).toNat - 2680 :=
    toNat_sub_of_le (S := 2680) (by rw [hw] at hN; omega)
  have hWW : ∀ {p : BitVec 64}, InRegions a.bl0 p → WalkW c.m0 a.bl0 p :=
    fun ⟨x, hx, hp⟩ ↦ ⟨x, List.mem_append_right _ hx, hp⟩
  have hsc : ∀ {p : BitVec 64}, scratch c.m0 (c.S + walkFrame) p ↔
      (rspOf c.m0).toNat - (c.S + walkFrame) ≤ p.toNat ∧ p.toNat < (rspOf c.m0).toNat :=
    scratch_iff hN
  have hlive : LiveSwap a.σ0 σ' a.bl0 (bl' ++ eb ++ tableNew a.tb0 s.tb) := by
    intro b
    rw [D.live, mem_eraseAll_iff hon.rt.2.2.1.2.1 fun x hx ↦ hon.held.pos x (hds x hx), acc.live b]
    simp only [heldBlocks, List.mem_append]
    constructor
    · rintro ⟨hA | (hB | hE) | hT', hnd⟩
      · exact .inl hA
      · exact .inr (.inl (.inl ((hbl b).mpr ⟨hB, hnd⟩)))
      · exact .inr (.inl (.inr hE))
      · exact .inr (.inr hT')
    · rintro (hA | (hB | hE) | hT')
      · exact ⟨.inl hA, fun hd' ↦ acc.not_old hon hA.1 hA.2 (hds b hd')⟩
      · exact ⟨.inr (.inl (.inl ((hbl b).mp hB).1)), ((hbl b).mp hB).2⟩
      · exact ⟨.inr (.inl (.inr hE)), fun hd' ↦ heb b hE (hds b hd')⟩
      · exact ⟨.inr (.inr hT'), fun hd' ↦ hon.tableNew_not_block hT' (hds b hd')⟩
  refine ⟨⟨⟨hsv, F2.1⟩, F2.2.1, F2.2.2.1, fun p hp ↦ ?_, fun p ho ↦ ?_, F2.2.2.2.2.2⟩,
    fun p ho ↦ F2.2.2.2.2.1 p ho, hlive, fun b hb ↦ ?_⟩
  · -- memory outside the runtime's, the stack, the writes and the unmapped bytes
    by_cases hW : (InRegions c.fixedRegs p ∨ TableMem s.tb p ∨ c.CS p) ∨ c.CS p
    · have hcs : ∀ {q : BitVec 64}, c.CS q → scratch c.m0 (c.S + walkFrame) q := fun hq ↦ by
        rw [hon.cs_iff, hR] at hq
        rw [hsc]
        omega
      rcases hW with (⟨r, hr, hin⟩ | hT' | hC) | hC
      · simp only [Ctx.fixedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · -- the frame: the stack below the entry's RSP, or the return address, which is kept
          rw [hon.frame_iff, hR] at hin
          by_cases hlt : p.toNat < (rspOf c.m0).toNat
          · exact (hp (.inr (.inl (hsc.mpr ⟨by rw [hw]; omega, hlt⟩)))).elim
          · have hin8 : InRange (rspOf c.m0) 8 p := by
              rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
              unfold frameBytes at hin
              rw [hw] at hin
              omega
            have e := ProverX64V3Clmul.Execute.SegWalk.base_off (rspOf c.m0) p
            rw [← e]
            exact ret_bytes hon acc D hds hd hin8
        all_goals exact (hp (.inr (.inr (.inl (.inl
          ⟨_, by simp [Ctx.res, Ctx.ma, Ctx.ra, Ctx.la], hin⟩))))).elim
      · exact (hp (.inr (.inr (.inl (.inr hT'))))).elim
      · exact (hp (.inr (.inl (hcs hC)))).elim
      · exact (hp (.inr (.inl (hcs hC)))).elim
    · exact F2.2.2.2.1 p fun h' ↦ by
        rcases h' with h' | h' | h' | h'
        · exact hp (.inl h')
        · exact hW h'
        · exact hp (.inr (.inr (.inl (.inl (hWW h')))))
        · exact hp (.inr (.inr (.inr h')))
  · rcases F2.2.2.2.2.1 p ho with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl (hWW h')))
  · -- each block handed out or the start's
    have hbH : b ∈ heldBlocks a s eb := by
      simp only [List.mem_append] at hb
      rcases hb with (hb | hb) | hb
      · exact hheld ((hbl b).mp hb).1
      · simp [heldBlocks, hb]
      · simp [heldBlocks, hb]
    rcases acc.src b hbH with h0 | ho
    · exact .inl h0
    have hl : b ∈ σ'.live := (hlive b).mpr (.inr hb)
    obtain ⟨hown, -, hlm⟩ := F2.2.2.1
    obtain ⟨hmap, hnw, -⟩ := hlm b hl
    exact .inr ⟨hmap, hnw, fun i hi ↦ ⟨(ho i hi).1, hown b hl i hi, (ho i hi).2⟩⟩

end

/-! ## Leaves by their shape -/

@[expose] public section

/-- **What a proof reads of a leaf**: its conditions, its stop, its writes and some registers. -/
structure LSpec where
  conds : List (SBool × Bool)
  stop : Stop
  mem : List Write
  regs : List (Reg64 × Sym)

/-- The leaf has the shape. -/
def LeafIs (lf : Leaf) (sp : LSpec) : Prop :=
  lf.conds = sp.conds ∧ lf.stop = sp.stop ∧ lf.S.mem = sp.mem ∧ ∀ rv ∈ sp.regs, lf.S.reg rv.1 = some rv.2

/-- The leaves have the shapes, in order (a check the kernel runs on a walk's literal leaves). -/
def meets : List Leaf → List LSpec → Bool
  | [], [] => true
  | lf :: lv, sp :: sps =>
    decide (lf.conds = sp.conds) && decide (lf.stop = sp.stop) && decide (lf.S.mem = sp.mem) &&
      sp.regs.all (fun rv ↦ decide (lf.S.reg rv.1 = some rv.2)) && meets lv sps
  | _, _ => false

/-- **A leaf of leaves of the shapes** has one of them. -/
theorem meets_mem : ∀ {lv : List Leaf} {sps : List LSpec}, meets lv sps = true → ∀ lf ∈ lv,
    ∃ sp ∈ sps, LeafIs lf sp
  | [], _, _, _, h => absurd h List.not_mem_nil
  | _ :: _, [], h, _, _ => by simp [meets] at h
  | lf :: lv, sp :: sps, h, x, hx => by
    simp only [meets, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨sp, List.mem_cons_self, h1, h2, h3, h4⟩
    · obtain ⟨sp', hsp, hl⟩ := meets_mem h5 x hx
      exact ⟨sp', List.mem_cons_of_mem _ hsp, hl⟩

/-- A call's return address: the shapes' calls return to `i`. -/
def callsTo (i : Nat) (sps : List LSpec) : Bool :=
  sps.all fun sp ↦ match sp.stop with
    | .call _ j | .callAt _ j => j == i
    | _ => true

/-- **The walk's calls return where the environment says**. -/
theorem retOk_of_meets [Host] {env : Env} {k i : Nat} (hret : env.ret = (Host.addrOf (k + i)).toBitVec)
    {lv : List Leaf} {sps : List LSpec} (hm : meets lv sps = true) (hc : callsTo i sps = true) :
    ∀ lf ∈ lv, lf.stop.RetOk env k := by
  intro lf hlf
  obtain ⟨sp, hsp, -, hst, -⟩ := meets_mem hm lf hlf
  have := List.all_eq_true.mp hc sp hsp
  rw [hst]
  cases h : sp.stop <;> simp_all [Stop.RetOk]

end

/-! ## The objects the exits keep -/

public section
variable [Host] {c : Ctx} {s : LS} {L : Nat} {me m : MachineData} {ds : List Region} {σ' : RtState}
  {X : BitVec 64 → Prop}

/-- **A byte of a fixed region but the frame** keeps its value along the exit's run. -/
theorem Dropping.fixed_eq (D : Dropping c s X me ds σ' m) (h : On c s L me)
    (hds : ∀ x ∈ ds, x ∈ s.blocks) {r : Region} (hr : r ∈ c.fixedRegs.tail) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) (hX : ¬ X p) : m.dmem.get? p = me.dmem.get? p := by
  have hrf : r ∈ c.fixedRegs := List.mem_of_mem_tail hr
  have hrr : r ∈ s.regions c := List.mem_append_left _ hrf
  have hnw : NoWrap r.1 r.2 := h.held.disj.1 r hrr
  obtain ⟨hR1, -⟩ := h.R_bounds
  refine D.get_eq (h.held.notOwned p ⟨r, hrr, hp⟩) (fun hc ↦ ?_) hX (fun ⟨x, hx, hpx⟩ ↦ ?_) ?_
  · have hnw' : NoWrap (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := by
      unfold NoWrap; rw [toNat_sub_of_le hR1]; omega
    exact not_inRange_of_apart' hnw hnw' (h.held.stack.1 r (List.mem_append_right _ hr)) hp hc
  · have hxb := hds x hx
    have hpw := (List.pairwise_append.mp h.held.disj.2).2.2 r hrf x hxb
    exact not_inRange_of_apart' hnw (h.held.disj.1 x (List.mem_append_right _ hxb)) hpw hp hpx
  · have := h.held.mapped r hrf _ hp
    rwa [ProverX64V3Clmul.Execute.SegWalk.base_off] at this

omit [Host] in
/-- **The control bytes and the full buckets of an allocated links table** lie in its block. -/
theorem inTable {ctrl p : BitVec 64} {mask : Nat}
    (hnw : NoWrap (ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 32 (mask + 1)))
      (HashTable.ctrlOff 32 (mask + 1) + mask + 1 + 16))
    (hp : InRange ctrl (mask + 16) p ∨ ∃ i ≤ mask, InRange (SegRun.linkBucket ctrl i) 32 p) :
    InRange (ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 32 (mask + 1)))
      (HashTable.ctrlOff 32 (mask + 1) + mask + 1 + 16) p := by
  have hO : HashTable.ctrlOff 32 (mask + 1) = 32 * (mask + 1) := by
    unfold HashTable.ctrlOff; omega
  rw [hO] at hnw ⊢
  unfold NoWrap at hnw
  have hc := ctrl.isLt
  have hle : 32 * (mask + 1) ≤ ctrl.toNat := by
    by_contra hlt
    have e : (ctrl - BitVec.ofNat 64 (32 * (mask + 1))).toNat = 2 ^ 64 - 32 * (mask + 1) + ctrl.toNat := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * (mask + 1) < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  have hB : (ctrl - BitVec.ofNat 64 (32 * (mask + 1))).toNat = ctrl.toNat - 32 * (mask + 1) :=
    toNat_sub_of_le hle
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, hB]
  rcases hp with hp | ⟨i, hi, hp⟩
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hp
    omega
  · have hle' : 32 * (i + 1) ≤ ctrl.toNat := le_trans (by omega) hle
    unfold SegRun.linkBucket at hp
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_sub_of_le hle']; omega),
      toNat_sub_of_le hle'] at hp
    omega

/-- **The `Mem` stays** along the exit's run, none of its blocks given back. -/
theorem Dropping.memFull (D : Dropping c s X me ds σ' m) (h : On c s L me)
    (hds : ∀ x ∈ ds, x ∈ s.blocks) (hdm : ∀ x ∈ ds, x ∉ s.hm.blocks s.mem) :
    MemFullAt m.dmem c.ma s.hm s.mem := by
  have hM := h.held.mem
  have hblk : ∀ {p : BitVec 64}, InRegions (s.hm.blocks s.mem) p → m.dmem.get? p = me.dmem.get? p :=
    fun ⟨b, hb, hpb⟩ ↦ D.block_eq h hds (LS.mem_blocks.1 hb) (fun hb' ↦ hdm b hb' hb) hpb
  have htb : s.hm.t.mask ≠ 0 → ∀ {p : BitVec 64}, (InRange s.hm.ctrl (s.hm.t.mask + 16) p ∨
      ∃ i ≤ s.hm.t.mask, InRange (SegRun.linkBucket s.hm.ctrl i) 32 p) →
      m.dmem.get? p = me.dmem.get? p := fun hm0 {p} hp ↦ by
    have hTB : (s.hm.ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 32 (s.hm.t.mask + 1)),
        HashTable.ctrlOff 32 (s.hm.t.mask + 1) + s.hm.t.mask + 1 + 16) ∈ s.hm.blocks s.mem := by
      simp [MemHdrs.blocks, HashTable.block, hm0]
    have hnw := h.held.disj.1 _ (List.mem_append_right _ (LS.mem_blocks.1 hTB))
    exact hblk ⟨_, hTB, inTable hnw hp⟩
  -- The links table's header: its control pointer and mask.
  have hptr := hM.mem.links.hdr.ptr
  have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmask := hM.mem.links.hdr.mask
  rw [e] at hmask
  refine memFullAt_of_agree hM fun p hp ↦ ?_
  rcases hp with hp | hp | hp | ⟨i, hi, hfull, hp⟩
  · have hpm : InRange c.ma memBytes p := by
      rcases hp with hp | hp
      · exact inRange_mono (by unfold memBytes; omega) hp
      · exact ProverX64V3Clmul.Hints.inRange_sub (o := 760) (N := 4) (by unfold memBytes; omega) hp
    refine D.fixed_eq h hds (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs]) hpm fun hx ↦
      h.not_exitW (h.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs]))
        (h.fixed_apart (i := 2) (j := 0) (by decide) rfl rfl)
        (h.fixed_apart (i := 2) (j := 1) (by decide) rfl rfl)
        (h.fixed_apart (i := 2) (j := 3) (by decide) rfl rfl) hpm (D.xw p hx)
  · exact hblk hp
  · by_cases hm0 : s.hm.t.mask = 0
    · -- the static empty group
      rw [hm0] at hmask hp
      obtain ⟨hnw, hbt, hown, -, hap⟩ := h.held.empty.1 s.hm.ctrl hptr hmask
      obtain ⟨hR1, -⟩ := h.R_bounds
      have hnw' : NoWrap (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := by
        unfold NoWrap; rw [toNat_sub_of_le hR1]; omega
      have hp' : InRange s.hm.ctrl 16 p := by simpa using hp
      have hfr : ∀ {j : Nat} {r : Region}, c.fixedRegs[j]? = some r → Apart s.hm.ctrl 16 r.1 r.2 :=
        fun hj ↦ hap _ (List.mem_append_left _ (List.mem_of_getElem? hj))
      refine D.get_eq (hown p ⟨_, List.mem_singleton_self _, hp'⟩) (fun hc ↦
        not_inRange_of_apart' hnw hnw' (h.held.stack.2.1 hm0) hp' hc)
        (fun hx ↦ h.not_exitW hnw (hfr (j := 0) rfl) (hfr (j := 1) rfl) (hfr (j := 3) rfl) hp'
          (D.xw p hx)) (fun ⟨x, hx, hpx⟩ ↦ ?_) ?_
      · have hxr : x ∈ s.regions c := List.mem_append_right _ (hds x hx)
        exact not_inRange_of_apart' hnw (h.held.disj.1 x hxr) (hap x hxr) hp' hpx
      · have := hbt (p - s.hm.ctrl).toNat hp'
        rw [ProverX64V3Clmul.Execute.SegWalk.base_off] at this
        rw [this]; rfl
    · exact htb hm0 (.inl hp)
  · by_cases hm0 : s.hm.t.mask = 0
    · -- no full bucket in the empty table: its control byte is `EMPTY`
      exfalso
      have hmask0 := hmask
      rw [hm0] at hmask0
      obtain ⟨-, hbt, -⟩ := h.held.empty.1 s.hm.ctrl hptr hmask0
      have hi0 : i = 0 := by omega
      subst hi0
      have h1 := hM.mem.links.hdr.ctrlBytes 0 (by omega)
      have h2 := hbt 0 (by simp)
      rw [h1] at h2
      simp only [List.getElem_replicate, Option.some.injEq] at h2
      rw [h2] at hfull
      exact absurd hfull (by decide)
    · exact htb hm0 (.inr ⟨i, hi, hp⟩)

end

end ProverX64V3Clmul.Execute.WalkMem
