module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.TakenWalks
public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.Row.Post
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Model
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.IdxLook

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): the jump's state between cuts

From 4053 to the loop's head (126), the handler looks up `d`'s and `f`'s logarithms (`GPow::log_below`,
inlined). Between its cuts:

- `JSt`: the loop at `s`, a `Step` from the op's entry, the fixed locals kept, the step count
  (`1232`) and `f`'s low lane (`128`) as at the branch. A leaf that writes nothing keeps it
  (`JSt.quiet`), a call on the `Mem` gives it at the callee's `Mem` (`JSt.memCall`), and the store of
  the new `fp` at `92(%rsp)` gives it at the new `fp` (`JSt.fpWrite`).
- `jerr`: `NotAGPower`'s `ExecError::new`, then the error exit, `OpPost`'s error branch.
- The model (`runOp_jump_taken`, `runOp_jump_errD`, `runOp_jump_errF`, `runOp_jump_ok`) and the
  leaves' terms (`ltC_eval`, `trunc32_lt`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec execErrorNewLabel)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (ErrCallLeaf errRetS errRetLeaf err_exit)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (rsp_R)
open ProverAsm.Model.Execute (Op maxCells Mem Fault GPowTable runOp)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (K)

/-! ## The model -/

section
open LeanVM LeanVM.Semantics LeanVM.Prover ProverAsm.Model.Execute
variable {T : Type} [GPowTable T] (plan : Plan) (ks : Array KeccakState) (x : Mem T) (r : Run)
  (oc od of : Nat)

/-- **The jump taken**: `d`'s logarithm below the program's size, the new pc; `f`'s below
`MAX_CELLS`, the new `fp`. -/
public theorem runOp_jump_taken (hc : r.fp + oc < maxCells) (hd : r.fp + od < maxCells)
    (hf : r.fp + of < maxCells) (kc : InK (x.read (r.fp + oc)).1)
    (kd : InK (readD x (r.fp + oc) (r.fp + od)).1)
    (kf : InK (readF x (r.fp + oc) (r.fp + od) (r.fp + of)).1)
    (h0 : (x.read (r.fp + oc)).1.c0 ≠ 0) :
    runOp plan ks x r (.jump oc od of) = (do
        let (pc, y) ← (readF x (r.fp + oc) (r.fp + od) (r.fp + of)).2.2.gLogOr
          (readD x (r.fp + oc) (r.fp + od)).1.c0 plan.prog.size
          (.notAGPower (readD x (r.fp + oc) (r.fp + od)).1.c0)
        let (fp, z) ← y.gLogOr (readF x (r.fp + oc) (r.fp + od) (r.fp + of)).1.c0 maxCells
          (.notAGPower (readF x (r.fp + oc) (r.fp + od) (r.fp + of)).1.c0)
        pure (z, { r with pc, fp }, ks)) := by
  rw [runOp_jump_go plan ks x r oc od of hc hd hf kc kd kf, if_pos h0]

end

/-! ## The leaves' terms -/

section
variable [Kraken.Labels] {env : Env}

/-- **`d`'s exponent `e` (region `5`'s `8`) below the size `n`** (RDX), as `seta` leaves it. -/
public theorem ltC_eval {n e : Nat} (hn : env.regs .rdx = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64)
    (he : env.load 5 8 4 = BitVec.ofNat 64 e) (he32 : e < 2 ^ 32) :
    ltC.eval env = decide (e < n) := by
  have hc : ((SBool.cmp .ult .W64 (.reg .rdx) (.load 5 8 4)).not.and
      (SBool.cmp .eq .W64 (.reg .rdx) (.load 5 8 4)).not).eval env = decide (e < n) := by
    show ((!CmpOp.apply .ult .W64 (env.regs .rdx) (env.load 5 8 4)) &&
      !CmpOp.apply .eq .W64 (env.regs .rdx) (env.load 5 8 4)) = _
    rw [hn, he, ult64 hn64 (by omega), eq64 hn64 (by omega), Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  show CmpOp.apply .eq .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (if ((SBool.cmp .ult .W64 (.reg .rdx) (.load 5 8 4)).not.and
      (SBool.cmp .eq .W64 (.reg .rdx) (.load 5 8 4)).not).eval env = true then
      BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 1) = _
  rw [hc]
  by_cases h' : e < n <;> simp only [h', decide_true, decide_false, ↓reduceIte] <;> rfl

/-- A value's low 32 bits are a `u32`. -/
public theorem trunc32_lt (t : Sym) : ((Sym.un .trunc .W32 t).eval env).toNat < 2 ^ 32 := by
  show (UnOp.apply .trunc .W32 (t.eval env)).toNat < _
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
  omega

end

/-! ## The state between cuts -/

@[expose] public section

/-- **Between the jump's cuts**, from the op's entry `m0` in `s0`: the loop at `s` (`On`), a `Step`
from `s0`, the fixed locals kept; the step count (`1232`) and `f`'s low lane `fw` (`128`). -/
structure JSt [Host] (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (fw : Nat) (s : LS)
    (m : MachineData) : Prop where
  on0 : On c s0 L m0
  on : On c s L m
  step : Step c s0 s [] m0 m
  keeps : KeepsSlots c m0 m
  steps : WordAt m.dmem (c.slot 1232) 8 s0.r.steps
  f128 : WordAt m.dmem (c.slot 128) 8 fw

end

public section

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData} {fw : Nat} {s : LS}

/-- **A leaf that writes nothing** keeps `JSt`; memory as before. -/
theorem JSt.quiet {m m' : MachineData} (P : JSt c s0 L m0 fw s m) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    (hm : Match (c.env m ex ro ret) S m') (hmem : S.mem = [])
    (hrsp : S.reg .rsp = some (.ptr 0 8)) : JSt c s0 L m0 fw s m' ∧ m'.dmem = m.dmem := by
  have hd : m'.dmem = m.dmem := hm.dmem_eq_ro hwf hmem
  refine ⟨⟨P.on0, P.on.congr hd ((rsp_R hm hrsp).trans P.on.rsp.symm) hm.df,
    Step.trans P.on0 P.on P.step (Step.of_fixed P.on (fun p hp ↦ by rw [hd]; exact hp)
      (W := fun _ ↦ False) (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim)),
    fun p hp ↦ by rw [hd]; exact P.keeps p hp, hd ▸ P.steps, hd ▸ P.f128⟩, hd⟩

/-- **A leaf that writes only spills** (`frameFree`, RSP `R`): the loop, the `Step` and the fixed
locals, for an error exit. -/
theorem JSt.spill {m m' : MachineData} (P : JSt c s0 L m0 fw s m) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    (hm : Match (c.env m ex ro ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hok : frameFree false ro lim = true) :
    On c s L m' ∧ Step c s0 s [] m0 m' ∧ KeepsSlots c m0 m' := by
  obtain ⟨hon, hkeep, hstep⟩ := P.on.leaf hwf hm hrsp hw hok
  exact ⟨hon, Step.trans P.on0 P.on P.step hstep,
    fun p hp ↦ (hkeep p (.inl hp)).trans (P.keeps p hp)⟩

/-- **The new `fp`**: a leaf that writes only `fp`'s slot (`92`, `w` there), RSP `R`, gives `JSt`
at the loop with `fp` `w`. -/
theorem JSt.fpWrite {m m' : MachineData} (P : JSt c s0 L m0 fw s m) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    (hm : Match (c.env m ex ro ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hw : writesWithin S [(0, 100, 104)] = true) {w : Nat} (hfp : WordAt m'.dmem (c.slot 92) 4 w) :
    JSt c s0 L m0 fw { s with r := { s.r with fp := w } } m' := by
  have hon := P.on
  have hnw := hon.frame_noWrap
  have hk : Kept m.dmem m'.dmem := hm.kept_ro hwf
  have hs : SameOutside m.dmem m'.dmem (limW (c.env m ex ro ret) [(0, 100, 104)]) :=
    hm.sameOutside_within hwf hw
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  -- The written bytes: frame bytes `100` to `104`.
  have hW : ∀ p, limW (c.env m ex ro ret) [(0, 100, 104)] p →
      (c.R - 8#64).toNat + 100 ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + 104 := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_singleton] at hq
    subst hq
    rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨h1, h2⟩
  have hoff : ∀ {o n : Nat}, o + 8 + n ≤ frameBytes → 0 < n → (o + 8 + n ≤ 100 ∨ 104 ≤ o + 8) →
      ∀ p, InRange (c.slot o) n p → limW (c.env m ex ro ret) [(0, 100, 104)] p → False :=
    fun hle hn ho p hp hw' ↦ by
      have h1 := slot_range hnw hle hn hp
      have h2 := hW p hw'
      omega
  have hF : frameBytes = 2696 := rfl
  have hslots : ∀ p, slotBytes c p → limW (c.env m ex ro ret) [(0, 100, 104)] p → False :=
    fun p hp hw' ↦ by
      obtain ⟨r, hr, h1, h2⟩ := slot_ranges hnw hp
      have hsr : ∀ r ∈ slotRanges, r.1 + r.2 ≤ 100 ∨ 104 ≤ r.1 := by decide
      have := hsr r hr
      have h3 := hW p hw'
      omega
  have hon' : On c { s with r := { s.r with fp := w } } L m' := by
    refine hon.of_fixedFp ((rsp_R hm hrsp)) (hm.df.trans hon.df) hk hs (fun p hp ↦ ?_) hfp
    have hfr : InRange (c.R - 8#64) frameBytes p := by
      have h1 := hW p hp
      unfold NoWrap at hnw
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
      omega
    refine ⟨⟨c.frameReg, by simp [Ctx.fixedRegs], hfr⟩,
      hon.not_heldReadsO_of_fixed (i0 := 0) rfl (by decide) hfr (fun h ↦ absurd h (by decide))
        (fun h ↦ hoff (o := 956) (by rw [hF]) (by decide) (by decide) p h hp)
        (fun h ↦ hoff (o := 1488) (by rw [hF]) (by decide) (by decide) p h hp),
      fun h ↦ hslots p h hp⟩
  have hstep : Step c s { s with r := { s.r with fp := w } } [] m m' :=
    (Step.of_fixed hon hk hs fun p hp ↦ ⟨c.frameReg, by simp [Ctx.fixedRegs], by
      have h1 := hW p hp
      unfold NoWrap at hnw
      show InRange (c.R - 8#64) frameBytes p
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
      omega⟩).withR _
  exact ⟨P.on0, hon', Step.trans P.on0 hon P.step hstep,
    fun p hp ↦ (hs p (hslots p hp)).trans (P.keeps p hp),
    wordAt_keep P.steps fun p hp ↦ hs p (hoff (o := 1232) (by rw [hF]) (by decide) (by decide) p hp),
    wordAt_keep P.f128 fun p hp ↦ hs p (hoff (o := 128) (by rw [hF]) (by decide) (by decide) p hp)⟩

/-- **A call on the `Mem`** from a leaf that writes only the return address (`R - 8`): at the
return, `JSt` with the callee's `Mem` `x'`, runtime and `TABLE`; the call's result; the callee-saved
registers. -/
theorem JSt.memCall {m : MachineData} (P : JSt c s0 L m0 fw s m) {ret : BitVec 64}
    (hwf : (c.env m [] [] ret).WFRo) {S : SState} {st1 : MachineState}
    (hm1 : Match (c.env m [] [] ret) S st1.data) (hrsp1 : S.reg .rsp = some (.ptr 0 0))
    (hw : writesWithin S [(0, 0, 8)] = true) {l : Label} {i : Nat}
    (hpc : Stop.Ok (c.env m [] [] ret) k st1 (.call l i)) {Pr : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (hspec : SpecOrStop (Kraken.label! l) Pr Q)
    (hP : MemCallPre c.rt c.S s.σ c.ma s.hm s.mem s.tb st1.data → Pr st1.data)
    {x' : Mem GPow} {ret' : MemHdrs → MachineData → Prop}
    (hQ : ∀ m', Q st1.data m' →
      MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb x' (fun _ ↦ False) [] ret' st1.data m')
    (hbaby : BabyBlocksPos) {R : MachineState → Prop}
    (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i) →
      ∀ (σ' : RtState) (hm' : MemHdrs) (tb' : Option Hints.GPowHdr),
      JSt c s0 L m0 fw { s with σ := σ', mem := x', hm := hm', tb := tb' } st2.data →
      ret' hm' st2.data → Saved st1.data st2.data → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st1 := by
  have hnw := P.on.frame_noWrap
  refine P.on.memCall_leaf (k := k) hwf hm1 hrsp1 hw (hl := false) (by decide) hpc hspec hP
    (ret' := fun x'' eb hm' m' ↦ x'' = x' ∧ eb = [] ∧ ret' hm' m')
    (fun m' hq ↦ ⟨x', [], (hQ m' hq).ret_mono fun _ _ hr ↦ ⟨rfl, rfl, hr⟩⟩) (Wc := fun _ ↦ False)
    (fun _ hp ↦ hp.elim) hbaby hstop
    fun st2 hpc2 x'' eb σ' hm' tb' hon hstep hret hkeep hsv hfr hs ↦ ?_
  obtain ⟨rfl, rfl, hret⟩ := hret
  have hkeepF : ∀ p, InRange c.R walkFrame p → st2.data.dmem.get? p = m.dmem.get? p := fun p hp ↦
    (hfr p hp id).trans (hs p (E3.not_leafW_ret hnw hp))
  have wk : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → WordAt m.dmem (c.slot o) n v →
      WordAt st2.data.dmem (c.slot o) n v := fun hle' hn hw' ↦
    wordAt_keep hw' fun p hp ↦ hkeepF p (E3.slot_above hnw hle' hn hp)
  exact cont st2 hpc2 σ' hm' tb' ⟨P.on0, hon, Step.trans P.on0 P.on P.step hstep,
    fun p hp ↦ (hkeepF p (E3.local_above (hl := false) hnw (.inl hp))).trans (P.keeps p hp),
    wk (by decide) (by decide) P.steps, wk (by decide) (by decide) P.f128⟩ hret hsv

/-- **`NotAGPower`'s `ExecError::new`, then the error exit**: from the loop at `s` (a `Step` from
the entry, the fixed locals kept), the walk from `i` (only the call, `ErrCallLeaf`, the program
from `40(%rsp)`, tag `3`) and the return's (`errRetLeaf`s): `OpPost`'s error branch, `runOp`
failing with `f`. -/
theorem jerr (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hbaby : BabyBlocksPos) (h0 : On c s0 L m0) {op : Op} {st : MachineState}
    (hon : On c s L st.data) (hst : Step c s0 s [] m0 st.data) (hk : KeepsSlots c m0 st.data)
    {i i1 : Nat} {SE : SState} {lim : List (Nat × Nat × Nat)} {lvr : List Leaf}
    (wE : run code jt [] i sNone = some [⟨[], SE, .call execErrorNewLabel i1⟩])
    (hE : ErrCallLeaf SE 40 3 lim)
    (wEr : run code jt [7658] i1 (errRetS true) = some lvr)
    (hEr : ((run code jt [7658] i1 (errRetS true)).getD []).all errRetLeaf = true)
    (hpc : st.pc = Host.addrOf (k + i)) {f : Fault}
    (hrun : runOp c.plan s0.ks s0.mem s0.r op = .error f) :
    Eventually (step1 Host.exe) (OpPost c k s0 L op m0) st := by
  set env1 := c.env st.data [] [] (Host.addrOf (k + i1)).toBitVec with henv1
  have hwf1 : env1.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm1 : Match env1 sNone st.data :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  refine walk_then hpl wE hwf1 ⟨rfl, trivial⟩ hpc hm1 ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
  refine (err_exit hpl hS hbaby hE (by decide) (by decide) (by decide) wEr hEr
    (st0 := st) hon hm2 hpc2 (hon.slot (w := (40, 8, c.ph.program.toNat))
      (by simp [slotWords]))).mono ?_
  rintro st' (⟨hpc3, kl, s', eb, hon3, hstep3, herrAt, hfresh, -⟩ | hst3)
  · exact .inl ⟨fun p hp ↦ (kl p (.inl hp)).trans (hk p hp),
      .inr (.inr ⟨hpc3, s', eb, f, hon3, Step.trans h0 hon hst hstep3, herrAt, hfresh, hrun⟩)⟩
  · exact .inr hst3

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
