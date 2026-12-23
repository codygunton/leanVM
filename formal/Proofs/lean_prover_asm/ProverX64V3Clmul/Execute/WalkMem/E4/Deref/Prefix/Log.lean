module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Look
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Push
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Entry
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.PowRun
public import ProverX64V3Clmul.Execute.HeapBaseMiss

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `a2`, from the pointer to the mode's dispatch

From `AtPtr` at 3451, `p` the read's word (`Deref.derefA2`):

- `p`'s upper limbs nonzero: `WildPointer` (`runOp_deref_wild`), the error exit.
- Else `pAddr = p.c0`: its logarithm `b` below `MAX_CELLS` by the g-power index (`probe`) or
  `GPow::log_miss` (`MemLogMissSpec`); `a2 = b + o2` in range goes to the `a3` check
  (`a2_check`); else the product `pAddr · g^o2`'s logarithm (`prod_step`), `WildPointer` without one.
- The `a3` check (`a3_check` after the product): `a3 = fp + o3` past `MAX_CELLS` is
  `OutOfMemory` (`runOp_deref_a3`), else the dispatch (4854) in `AtMode`.

`prefix_log` composes them; `PSt.err` is an `ExecError::new` call leaf, then the error exit.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec execErrorNewLabel)
open ProverX64V3Clmul.Hints.FindProof (Co mixB homeOf kOf kOf_eq)
open ProverX64V3Clmul.Execute.HeapBase (logMiss_lt)
open LeanVM.Semantics (DerefMode)
open LeanVM.Parameters (K g)
open ProverAsm.Model.Execute (Mem maxCells asBase derefA2 runOp GPowTable)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem.E3 (slot_load)
open ProverX64V3Clmul.Execute.WalkMem.E3.Set (cellAt_of_ge)

public section

/-! ## The model -/

/-- `g_log_below` by its table's: the logarithm and the table. Stated for any table, so that the
kernel cannot unfold `GPow`'s. -/
theorem gLogBelow_eq {T : Type} [GPowTable T] (x : Mem T) (y : K) (bound : Nat) :
    x.gLogBelow y bound =
      ((GPowTable.logBelow x.g y bound).1, { x with g := (GPowTable.logBelow x.g y bound).2 }) :=
  rfl

section
variable {x : Mem GPow} {y : K} {bound : Nat}

/-- **The index has `y`** with exponent `e`: `g_log_below` is it if below `bound`, the machine
unchanged. -/
theorem gLogBelow_found {e : Nat} (h : x.g.index.find y = some e) :
    x.gLogBelow y bound = (if e < bound then some e else none, x) := by
  have ht : GPowTable.logBelow x.g y bound = ((some e).filter (· < bound), x.g) :=
    ProverAsm.Model.Hints.GPow.logBelow_of_lookup_some h
  rw [gLogBelow_eq, ht]
  by_cases hb : e < bound <;> simp [hb, Option.filter]

/-- **The index misses `y`**: `g_log_below` is `GPow::log_miss`. -/
theorem gLogBelow_miss (h : x.g.index.find y = none) :
    x.gLogBelow y bound = ((x.g.logMiss y bound).1, { x with g := (x.g.logMiss y bound).2 }) := by
  have ht : GPowTable.logBelow x.g y bound = x.g.logMiss y bound :=
    ProverAsm.Model.Hints.GPow.logBelow_of_lookup_none h
  rw [gLogBelow_eq, ht]

end

/-- `Mem::ensure` keeps the cells. -/
theorem ensure_cells {x : Mem GPow} {a : Nat} : (x.ensure a).cells = x.cells := by
  unfold ProverAsm.Model.Execute.Mem.ensure ProverAsm.Model.Execute.Mem.grow
    ProverAsm.Model.Execute.Mem.reserve
  split <;> rfl

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData} {o1 o2 o3 : Nat}
  {mode : DerefMode}

omit [Host] in
/-- **`a3` past `MAX_CELLS`** after `a2`: `OutOfMemory`. -/
theorem runOp_deref_a3 {pAddr : K} {q : Nat × Mem GPow} (h1 : a1Of s0 o1 < maxCells)
    (hp : asBase (pOf s0 o1) = some pAddr)
    (hq : derefA2 (mReadOf s0 o1) (pOf s0 o1) pAddr o2 = .ok q) (h3 : maxCells ≤ s0.r.fp + o3) :
    runOp c.plan s0.ks s0.mem s0.r (.deref o1 o2 o3 mode) = .error .outOfMemory := by
  rw [runOp_deref_ok _ _ _ _ _ _ _ _ h1 hp, hq, cellAt_of_ge h3]
  rfl

omit [Host] in
/-- **No `a2`**: `derefA2`'s fault. -/
theorem runOp_deref_a2 {pAddr : K} {f : ProverAsm.Model.Execute.Fault} (h1 : a1Of s0 o1 < maxCells)
    (hp : asBase (pOf s0 o1) = some pAddr)
    (hq : derefA2 (mReadOf s0 o1) (pOf s0 o1) pAddr o2 = .error f) :
    runOp c.plan s0.ks s0.mem s0.r (.deref o1 o2 o3 mode) = .error f := by
  rw [runOp_deref_ok _ _ _ _ _ _ _ _ h1 hp, hq]
  rfl

/-! ## The error exits -/

/-- **`ExecError::new`, then the error exit**, from `PSt` at the call leaf (`err_exit`): `E3.OpErr`
with `runOp`'s fault `f`; or a stop. -/
theorem PSt.err (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {s : LS} {st0 st1 : MachineState}
    (P : PSt c s0 L m0 o3 mode s st0.data) {q t : Nat} {lim : List (Nat × Nat × Nat)}
    {S1 : SState} (hL : ErrCallLeaf S1 q t lim) (ht5 : t ≠ 5)
    (htb : ∀ i < 4, Sym.byteOf (BitVec.ofNat 64 t) i = UInt8.ofNat (t / 256 ^ i)) (ht : t < 2 ^ 32)
    {i1 : Nat} {cuts : List Nat} {lv : List Leaf} {al : Bool}
    (hw2 : run ExecuteMem.code jt cuts i1 (errRetS al) = some lv)
    (hlv : ((run ExecuteMem.code jt cuts i1 (errRetS al)).getD []).all errRetLeaf = true)
    (hm1 : Match (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) S1 st1.data)
    (hpc1 : Stop.Ok (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) k st1
      (.call execErrorNewLabel i1))
    (hprog : WordAt st0.data.dmem (c.slot q) 8 c.ph.program.toNat)
    {f : ProverAsm.Model.Execute.Fault}
    (hrun : runOp c.plan s0.ks s0.mem s0.r (.deref o1 o2 o3 mode) = .error f)
    {R : MachineState → Prop} (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st)
    (herr : ∀ st, E3.OpErr c k s0 L (.deref o1 o2 o3 mode) m0 st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st1 := by
  refine (err_exit hpl hS hbaby hL ht5 htb ht hw2 hlv P.on hm1 hpc1 hprog).bind ?_
  rintro st (⟨hpc3, kl, s', eb, hon, hstep, herrAt, hfresh, -⟩ | hst)
  · exact herr st ⟨fun p hp ↦ (kl p (.inl hp)).trans (P.keeps p (.inl hp)), hpc3, s', eb, f, hon,
      Step.trans P.on0 P.on P.step hstep, herrAt, hfresh, hrun⟩
  · exact hstop st hst

/-- **An `ExecError::new` walk** (from `i`, only the call), then the error exit. -/
theorem PSt.errWalk (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {s : LS} {st : MachineState} (P : PSt c s0 L m0 o3 mode s st.data)
    {i i1 q t : Nat} {lim : List (Nat × Nat × Nat)} {S1 : SState}
    (hw : run ExecuteMem.code jt [] i sNone = some [⟨[], S1, .call execErrorNewLabel i1⟩])
    (hL : ErrCallLeaf S1 q t lim) (ht5 : t ≠ 5)
    (htb : ∀ i < 4, Sym.byteOf (BitVec.ofNat 64 t) i = UInt8.ofNat (t / 256 ^ i)) (ht : t < 2 ^ 32)
    {cuts : List Nat} {lv : List Leaf} {al : Bool}
    (hw2 : run ExecuteMem.code jt cuts i1 (errRetS al) = some lv)
    (hlv : ((run ExecuteMem.code jt cuts i1 (errRetS al)).getD []).all errRetLeaf = true)
    (hpc : st.pc = Host.addrOf (k + i))
    (hprog : WordAt st.data.dmem (c.slot q) 8 c.ph.program.toNat)
    {f : ProverAsm.Model.Execute.Fault}
    (hrun : runOp c.plan s0.ks s0.mem s0.r (.deref o1 o2 o3 mode) = .error f)
    {R : MachineState → Prop} (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st)
    (herr : ∀ st, E3.OpErr c k s0 L (.deref o1 o2 o3 mode) m0 st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  set env := c.env st.data [] [] (Host.addrOf (k + i1)).toBitVec with henv
  have hwf : env.WFRo := P.on.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sNone st.data :=
    P.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  exact walk_then hpl hw hwf ⟨rfl, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ P.err hpl hS hbaby hL ht5 htb ht hw2 hlv hm1 hpc1 hprog hrun hstop
      herr, trivial⟩

/-- **`OutOfMemory` for `a3`** (4842). -/
theorem PSt.oom (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {s : LS} {st : MachineState} (P : PSt c s0 L m0 o3 mode s st.data)
    (hpc : st.pc = Host.addrOf (k + 4842)) {f : ProverAsm.Model.Execute.Fault}
    (hrun : runOp c.plan s0.ks s0.mem s0.r (.deref o1 o2 o3 mode) = .error f)
    {R : MachineState → Prop} (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st)
    (herr : ∀ st, E3.OpErr c k s0 L (.deref o1 o2 o3 mode) m0 st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st :=
  P.errWalk hpl hS hbaby oom_leaves.1 oom_leaves.2.1 (by decide) (by decide) (by decide)
    (al := false) pOomA3Ret oom_leaves.2.2 hpc (P.iter0.keep P.keeps).2.2.2.2.2.1 hrun hstop herr

/-- **`WildPointer` for the product** (7833). -/
theorem PSt.wild2 (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {s : LS} {st : MachineState} (P : PSt c s0 L m0 o3 mode s st.data)
    (hpc : st.pc = Host.addrOf (k + 7833)) {f : ProverAsm.Model.Execute.Fault}
    (hrun : runOp c.plan s0.ks s0.mem s0.r (.deref o1 o2 o3 mode) = .error f)
    {R : MachineState → Prop} (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st)
    (herr : ∀ st, E3.OpErr c k s0 L (.deref o1 o2 o3 mode) m0 st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st :=
  P.errWalk hpl hS hbaby wild2_leaves.1 wild2_leaves.2.1 (by decide) (by decide) (by decide)
    (al := false) pWild2Ret wild2_leaves.2.2 hpc
    (P.on.slot (w := (40, 8, c.ph.program.toNat)) (by simp [slotWords])) hrun hstop herr

/-! ## The steps -/

/-- What every step from the pointer shares: the op's entry, `a1` in range, `p` the base field
element `pAddr`. -/
structure PtrCtx (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (o1 o2 o3 : Nat)
    (mode : DerefMode) (pAddr : K) : Prop where
  pre : OpPre c s0 L (.deref o1 o2 o3 mode) m0
  lt1 : a1Of s0 o1 < maxCells
  base : asBase (pOf s0 o1) = some pAddr

/-- The op's fields `o2` and `o3`, below `2^32`; EBX `o2`; `fp` below `2^32`. -/
theorem PtrCtx.fields {pAddr : K} (H : PtrCtx c s0 L m0 o1 o2 o3 mode pAddr) :
    o2 < 2 ^ 32 ∧ o3 < 2 ^ 32 ∧ (reg m0 .rbx).toNat % 2 ^ 32 = o2 ∧ s0.r.fp < 2 ^ 32 := by
  have hf : derefFields m0.dmem (c.ph.ops + BitVec.ofNat 64 (48 * s0.r.pc)) o1 o2 o3 mode :=
    H.pre.fields
  obtain ⟨-, -, -, -, -, -, -, hbx, -, -, -⟩ := H.pre.regs
  have ho2 : o2 < 2 ^ 32 := E1.wordAt_lt hf.2.2.1
  have ho3 : o3 < 2 ^ 32 := E1.wordAt_lt hf.2.2.2
  have hrbx : (reg m0 .rbx).toNat = o2 + 2 ^ 32 * o3 := word_halves hbx hf.2.2.1 (by
    rw [BitVec.add_assoc]; exact hf.2.2.2)
  exact ⟨ho2, ho3, by omega, E1.wordAt_lt H.pre.on.held.fp⟩

/-- The registers and the slot every step keeps: R13 the entry's (`pc + 2`), the read's count at
`720(%rsp)`. -/
structure PKeep (c : Ctx) (s0 : LS) (m0 : MachineData) (o1 : Nat) (m : MachineData) : Prop where
  r13 : reg m .r13 = reg m0 .r13
  r1 : WordAt m.dmem (c.slot 720) 8 (s0.mem.read (a1Of s0 o1)).2.1

omit [Host] in
/-- `PKeep` past a leaf with no store that keeps R13. -/
theorem PKeep.quiet {m m' : MachineData} (h : PKeep c s0 m0 o1 m) (hd : m'.dmem = m.dmem)
    (h13 : reg m' .r13 = reg m .r13) : PKeep c s0 m0 o1 m' :=
  ⟨h13.trans h.r13, hd ▸ h.r1⟩

/-- `PKeep` past a call on the `Mem` that keeps the frame above `R` and the callee-saved R13. -/
theorem PKeep.call {s : LS} {m m' : MachineData} (P : PSt c s0 L m0 o3 mode s m)
    (h : PKeep c s0 m0 o1 m)
    (hfr : ∀ p, InRange c.R walkFrame p → m'.dmem.get? p = m.dmem.get? p)
    (h13 : reg m' .r13 = reg m .r13) : PKeep c s0 m0 o1 m' :=
  ⟨h13.trans h.r13, wordAt_keep h.r1 fun p hp ↦
    hfr p (E3.slot_above P.on.frame_noWrap (by decide) (by decide) hp)⟩

/-- **At the dispatch** (4854) from a leaf: `AtMode`. -/
theorem atMode {pAddr : K} (H : PtrCtx c s0 L m0 o1 o2 o3 mode pAddr) {s : LS} {m : MachineData}
    (P : PSt c s0 L m0 o3 mode s m) (K' : PKeep c s0 m0 o1 m) {a2 : Nat}
    (hA : derefA2 (mReadOf s0 o1) (pOf s0 o1) pAddr o2 = .ok (a2, s.mem)) (ha2 : a2 < maxCells)
    (h3 : s0.r.fp + o3 < maxCells) (h14 : reg m .r14 = BitVec.ofNat 64 a2)
    (h10 : reg m .r10 = BitVec.ofNat 64 (s0.r.fp + o3)) : AtMode c s0 L m0 o1 o2 o3 mode a2 s m :=
  ⟨P.opRun, H.lt1, ⟨pAddr, H.base, hA⟩, ha2, h3, P.same,
    ⟨h14, h10, K'.r13.trans H.pre.regs.2.2.1⟩, K'.r1, P.modeByte, H.pre.pcLt⟩

/-- The loads every walk of the prefix makes: `fp` (`48(%rsp)`) and `o3` (`112(%rsp)`). -/
theorem PSt.loads {s : LS} {m : MachineData} (P : PSt c s0 L m0 o3 mode s m) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} :
    (c.env m ex ro ret).load 0 56 8 = BitVec.ofNat 64 s0.r.fp ∧
      (c.env m ex ro ret).load 0 120 8 = BitVec.ofNat 64 o3 :=
  ⟨slot_load (o := 48) (P.iter0.keep P.keeps).2.2.2.2.1, slot_load (o := 112) P.o3⟩

/-- **The `a3` check** (4837): from `a2` (R14) with the `Mem` `s.mem`, RBX `o3`: `OutOfMemory`
or the dispatch. -/
theorem a3_check (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {pAddr : K} (H : PtrCtx c s0 L m0 o1 o2 o3 mode pAddr) {s : LS}
    {st : MachineState} (P : PSt c s0 L m0 o3 mode s st.data) (K' : PKeep c s0 m0 o1 st.data)
    (hpc : st.pc = Host.addrOf (k + 4837)) {a2 : Nat}
    (hA : derefA2 (mReadOf s0 o1) (pOf s0 o1) pAddr o2 = .ok (a2, s.mem)) (ha2 : a2 < maxCells)
    (h14 : reg st.data .r14 = BitVec.ofNat 64 a2) (hbx : reg st.data .rbx = BitVec.ofNat 64 o3)
    {R : MachineState → Prop} (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st)
    (herr : ∀ st, E3.OpErr c k s0 L (.deref o1 o2 o3 mode) m0 st → Eventually (step1 Host.exe) R st)
    (hmode : ∀ st : MachineState, st.pc = Host.addrOf (k + 4854) → ∀ s a2,
      AtMode c s0 L m0 o1 o2 o3 mode a2 s st.data → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨-, ho3, -, hfp⟩ := H.fields
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := P.on.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sNone st.data :=
    P.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨h56, -⟩ := P.loads (ex := []) (ro := []) (ret := 0)
  have hc := a3C_eval (env := env) (r := .rbx) h56 hbx (by omega)
  obtain ⟨hw, ⟨qmem, qrsp, qkeep⟩, q10⟩ := a3_leaves
  have hmc : maxCells = 268435456 := rfl
  refine walk_then hpl hw hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, trivial⟩
  all_goals
    obtain ⟨P1, hd1⟩ := P.quiet hwf hm1 qmem qrsp
    have K1 := K'.quiet hd1 (hm1.regs .r13 _ (qkeep .r13 (by simp)))
    have hc' : (a3C .rbx).eval env = _ := hc1.1
    rw [hc] at hc'
  · exact hmode st1 hpc1 s a2 (atMode H P1 K1 hA ha2 (by have := of_decide_eq_true hc'; omega)
      ((hm1.regs .r14 _ (qkeep .r14 (by simp))).trans h14)
      ((hm1.regs .r10 _ q10).trans (a3S_eval h56 hbx)))
  · exact P1.oom hpl hS hbaby hpc1
      (runOp_deref_a3 H.lt1 H.base hA (by have := of_decide_eq_false hc'; omega)) hstop herr

/-- **The product's logarithm** (4733): from `derefA2`'s fallback with the `Mem` `s.mem`, `g^o2`
(`pow_entry`), the product `pAddr · g^o2` (4782) looked up in the index (`probe`) or by
`GPow::log_miss`: `WildPointer`, or the `a3` check with `a2` its logarithm. -/
theorem prod_step (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hlm : MemLogMissSpec c.rt c.S) (hbaby : BabyBlocksPos) {pAddr : K}
    (H : PtrCtx c s0 L m0 o1 o2 o3 mode pAddr) {s : LS} {st : MachineState}
    (P : PSt c s0 L m0 o3 mode s st.data) (K' : PKeep c s0 m0 o1 st.data)
    (hpc : st.pc = Host.addrOf (k + 4733))
    (hA : derefA2 (mReadOf s0 o1) (pOf s0 o1) pAddr o2 =
      s.mem.gLogOr (pAddr * g ^ o2) maxCells (.wildPointer (pOf s0 o1)))
    (hbx : reg st.data .rbx = reg m0 .rbx) (h10 : reg st.data .r10 = BitVec.ofNat 64 o3)
    (hbp : reg st.data .rbp = pAddr.lane.toBitVec)
    {R : MachineState → Prop} (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st)
    (herr : ∀ st, E3.OpErr c k s0 L (.deref o1 o2 o3 mode) m0 st → Eventually (step1 Host.exe) R st)
    (hmode : ∀ st : MachineState, st.pc = Host.addrOf (k + 4854) → ∀ s a2,
      AtMode c s0 L m0 o1 o2 o3 mode a2 s st.data → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨ho2, ho3, hrbx, hfp⟩ := H.fields
  have hmc : maxCells = 268435456 := rfl
  refine pow_entry hpl P hpc ho2 (by rw [hbx]; exact hrbx) fun st1 hpc1 P1 hd1 hcx1 hk1 ↦ ?_
  have K1 := K'.quiet hd1 (hk1 .r13 (by simp [powKept]))
  -- The product (4782): `y2 = pAddr · g^o2`, its home slot.
  set y2 := ProverAsm.FieldE.mul64 pAddr.lane.toBitVec (Pool.GPowers.powAcc 1#64 2#64 o2) with hy2d
  have hky2 : kOf y2 = pAddr * g ^ o2 := by
    show ProverAsm.FieldE.kOf _ = _
    rw [ProverAsm.FieldE.kOf_mul64, kOf_powAcc_g]
    congr 1
  rw [← hky2] at hA
  set env := c.env st1.data lookupEx [5] 0 with henv
  have hwf : env.WFRo := P1.on.lookup_wf 0
  have hm : Match env sMul st1.data := P1.on.lookup_match (P1.iter0.keep P1.keeps) 0
  have hco := P1.on.held.co
  set co := idxOf s.hm.gh s.mem.g with hcoDef
  have hn : env.load 2 88 8 = BitVec.ofNat 64 co.n := P1.on.l88
  have hy2 : prodS.eval env = y2 := by
    show (Field.Inv.mulT (.reg .rbp) (.reg .rcx)).eval env = _
    rw [Field.Inv.eval_mulT]
    show ProverAsm.FieldE.mul64 (reg st1.data .rbp) (reg st1.data .rcx) = _
    rw [hk1 .rbp (by simp [powKept]), hbp, hcx1]
  obtain ⟨hwP, ⟨p1mem, p1rsp, p1keep⟩, p1si, p1bx, p1ax, p1cx, p1dx, p1di, p1r12⟩ := prod_leaves
  refine walk_then hpl hwP hwf ⟨trivial, trivial, trivial⟩ hpc1 hm
    ⟨fun st2 ⟨_, hc, _⟩ ↦ ?_, fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
  · exact absurd (show (boundC prodS).eval env = true from hc.1)
      (by rw [boundC_false hco hn P1.on.l112]; decide)
  obtain ⟨P2, hd2⟩ := P1.quiet hwf hm2 p1mem p1rsp
  have K2 := K1.quiet hd2 (hm2.regs .r13 _ (p1keep .r13 (by simp)))
  have h2bx : reg st2.data .rbx = BitVec.ofNat 64 o3 :=
    (hm2.regs .rbx _ p1bx).trans ((hk1 .r10 (by simp [powKept])).trans h10)
  -- The probe of the index for `y2` (4809).
  obtain ⟨hwT, hT0, hT2, hT2cx⟩ := tag2_leaves
  obtain ⟨hwL, hL0, hL1, hL3⟩ := slot2_leaves
  have hmask : Modes.maskS.eval env = BitVec.ofNat 64 (co.n - 1) := by
    rw [Modes.maskS_eval (e := co.e) (hn.trans (by rw [hco.pow])), hco.pow]
  refine probe (tR := .rdi) (kR := .rsi) (exR := .r14) (xs := []) hpl hwT hwL hT0 ⟨hT2, hT2cx⟩ hL0
    hL1 hL1 hL3 (fun _ _ h he ↦ small2C_eval h he) (by simp) P2 hpc2
    ((hm2.regs .rax _ p1ax).trans hmask) ((hm2.regs .rcx _ p1cx).trans hn)
    ((hm2.regs .rdx _ p1dx).trans ((shR_eval hco hn _).trans (by rw [hy2])))
    ((hm2.regs .rdi _ p1di).trans P1.on.l104)
    ((hm2.regs .r12 _ p1r12).trans ((homeR_eval hco hn _).trans (by rw [hy2])))
    ((hm2.regs .rsi _ p1si).trans hy2) ?_ ?_
  · -- A miss (4829): `GPow::log_miss`.
    intro st3 hpc3 P3 hd3 hk3 hfind
    have K3 := K2.quiet hd3 (hk3 .r13 (by simp))
    have hlog := gLogBelow_miss (bound := maxCells) hfind
    obtain ⟨mw, mrsp, mrdi, mrdx, mkeep, hwM, hwR, ⟨r0mem, r0rsp, r0keep⟩, r0r14⟩ := miss2_leaves
    set env3 := c.env st3.data [] [] (Host.addrOf (k + 4834)).toBitVec with henv3
    have hwf3 : env3.WFRo := P3.on.env_wf (by simp) (by simp) (by simp)
    have hm3 : Match env3 sNone st3.data :=
      P3.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    refine walk_then hpl hwM hwf3 ⟨rfl, trivial⟩ hpc3 hm3 ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
    have hb2 : env3.regions[2]? = some (c.ma, memBytes) := rfl
    have hrdi : reg st4.data .rdi = c.ma + 48#64 := (hm4.regs .rdi _ mrdi).trans (eval_ptr hb2 48)
    have hrsi : reg st4.data .rsi = y2 :=
      (hm4.regs .rsi _ (mkeep .rsi (by simp))).trans ((hk3 .rsi (by simp)).trans
        ((hm2.regs .rsi _ p1si).trans hy2))
    have hrdx : (reg st4.data .rdx).toNat = maxCells := by rw [show reg st4.data .rdx = _ from hm4.regs .rdx _ mrdx]; rfl
    refine P3.memCall hwf3 hm4 mrsp mw hpc4 (hlm s.σ s.hm s.mem s.tb c.ma)
      (fun hP ↦ ⟨hP, hrdi, by rw [hrdx]; decide⟩)
      (x' := { s.mem with g := (s.mem.g.logMiss (kOf y2) maxCells).2 })
      (ret' := fun _ m' ↦ ProverX64V3Clmul.Hints.OptU32 m' (s.mem.g.logMiss (kOf y2) maxCells).1)
      (fun m' hQ ↦ by rw [hrsi, hrdx] at hQ; exact hQ) hbaby hstop
      fun st5 hpc5 σ' hm' tb' P5 hret hsv hfr ↦ ?_
    have K5 := PKeep.call P3 K3 hfr ((hsv.1 .r13 rfl).trans (hm4.regs .r13 _ (mkeep .r13 (by simp))))
    have h5bx : reg st5.data .rbx = BitVec.ofNat 64 o3 :=
      (hsv.1 .rbx rfl).trans ((hm4.regs .rbx _ (mkeep .rbx (by simp))).trans
        ((hk3 .rbx (by simp)).trans h2bx))
    set env5 := c.env st5.data [] [] 0 with henv5
    have hwf5 : env5.WFRo := P5.on.env_wf (by simp) (by simp) (by simp)
    have hm5 : Match env5 sNone st5.data :=
      P5.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    have hnone := none2C_eval (env := env5) hret.1
    refine walk_then hpl hwR hwf5 ⟨trivial, trivial, trivial⟩ hpc5 hm5
      ⟨fun st6 ⟨hm6, hc, hpc6⟩ ↦ ?_, fun st6 ⟨hm6, hc, hpc6⟩ ↦ ?_, trivial⟩
    all_goals
      obtain ⟨P6, hd6⟩ := P5.quiet hwf5 hm6 r0mem r0rsp
      have K6 := K5.quiet hd6 (hm6.regs .r13 _ (r0keep .r13 (by simp)))
      have hc' : none2C.eval env5 = _ := hc.1
      rw [hnone] at hc'
    · -- `None`: `WildPointer`.
      have h0 : (s.mem.g.logMiss (kOf y2) maxCells).1 = none := Option.isNone_iff_eq_none.mp hc'
      rw [h0] at hlog
      exact P6.wild2 hpl hS hbaby hpc6
        (runOp_deref_a2 H.lt1 H.base (hA.trans (Deref.gLogOr_none hlog))) hstop herr
    · -- `Some b`: the `a3` check, `a2 = b`.
      obtain ⟨b, hb⟩ : ∃ b, (s.mem.g.logMiss (kOf y2) maxCells).1 = some b := by
        cases h1 : (s.mem.g.logMiss (kOf y2) maxCells).1 with
        | none => rw [h1] at hc'; cases hc'
        | some b => exact ⟨b, rfl⟩
      rw [hb] at hlog
      have hbl : b < maxCells := logMiss_lt hb
      have hdx : (reg st5.data .rdx).setWidth 32 = BitVec.ofNat 32 b := hret.2 b hb
      have hdxN : (env5.regs .rdx).toNat % 2 ^ 32 = b := by
        have := congrArg BitVec.toNat hdx
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
        rw [show env5.regs .rdx = reg st5.data .rdx from rfl, this]
        omega
      exact a3_check hpl hS hbaby H P6 K6 hpc6 (hA.trans (Deref.gLogOr_some hlog)) hbl
        ((hm6.regs .r14 _ r0r14).trans (trunc32_eval hdxN))
        ((hm6.regs .rbx _ (r0keep .rbx (by simp))).trans h5bx) hstop herr hmode
  · -- Found (4837 below `MAX_CELLS`, 7833 past it).
    intro st3 e hpe P3 hd3 hk3 h14 _ hfind
    have K3 := K2.quiet hd3 (hk3 .r13 (by simp))
    have hlog := gLogBelow_found (bound := maxCells) hfind
    rcases hpe with ⟨hpc3, he⟩ | ⟨hpc3, he⟩
    · have he' : e < maxCells := by rw [hmc]; exact he
      simp only [he', ↓reduceIte] at hlog
      exact a3_check hpl hS hbaby H P3 K3 hpc3 (hA.trans (Deref.gLogOr_some hlog))
        (by rw [hmc]; exact he) h14 ((hk3 .rbx (by simp)).trans h2bx) hstop herr hmode
    · have he' : ¬ e < maxCells := by rw [hmc]; omega
      simp only [he', ↓reduceIte] at hlog
      exact P3.wild2 hpl hS hbaby hpc3
        (runOp_deref_a2 H.lt1 H.base (hA.trans (Deref.gLogOr_none hlog))) hstop herr

/-- **The `a2` check** (3643): the pointer's logarithm `b` (EDX) below `MAX_CELLS` with the `Mem`
`s.mem`: `a2 = b + o2` in range to the `a3` check, else the product (4733). -/
theorem a2_check (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hlm : MemLogMissSpec c.rt c.S) (hbaby : BabyBlocksPos) {pAddr : K}
    (H : PtrCtx c s0 L m0 o1 o2 o3 mode pAddr) {s : LS} {st : MachineState}
    (P : PSt c s0 L m0 o3 mode s st.data) (K' : PKeep c s0 m0 o1 st.data)
    (hpc : st.pc = Host.addrOf (k + 3643)) {b : Nat}
    (hlog : (mReadOf s0 o1).gLogBelow pAddr maxCells = (some b, s.mem)) (hb : b < maxCells)
    (hdx : (reg st.data .rdx).toNat % 2 ^ 32 = b) (hbx : reg st.data .rbx = reg m0 .rbx)
    (h10 : reg st.data .r10 = BitVec.ofNat 64 o3) (hbp : reg st.data .rbp = pAddr.lane.toBitVec)
    {R : MachineState → Prop} (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st)
    (herr : ∀ st, E3.OpErr c k s0 L (.deref o1 o2 o3 mode) m0 st → Eventually (step1 Host.exe) R st)
    (hmode : ∀ st : MachineState, st.pc = Host.addrOf (k + 4854) → ∀ s a2,
      AtMode c s0 L m0 o1 o2 o3 mode a2 s st.data → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨ho2, ho3, hrbx, hfp⟩ := H.fields
  have hmc : maxCells = 268435456 := rfl
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := P.on.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sNone st.data :=
    P.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨h56, -⟩ := P.loads (ex := []) (ro := []) (ret := 0)
  have ha2 := a2S_eval (env := env) hdx (show (env.regs .rbx).toNat % 2 ^ 32 = o2 by
    rw [show env.regs .rbx = reg st.data .rbx from rfl, hbx]; exact hrbx)
  have hbig := bigC_eval ha2 (by omega)
  have ha3 := a3C_eval (env := env) (r := .r10) h56 h10 (by omega)
  obtain ⟨hw, ⟨q0mem, q0rsp, q0keep⟩, ⟨q1mem, q1rsp, q1keep⟩, q114, q110⟩ := a2_leaves
  refine walk_then hpl hw hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- `a2` past `MAX_CELLS`: the product.
    have hc' : bigC.eval env = true := hc.1
    rw [hbig] at hc'
    have hge := of_decide_eq_true hc'
    obtain ⟨P1, hd1⟩ := P.quiet hwf hm1 q0mem q0rsp
    have hk : ∀ r ∈ [Reg64.r10, .rbx, .rbp, .r13, .r15], reg st1.data r = reg st.data r :=
      fun r hr ↦ hm1.regs r _ (q0keep r hr)
    exact prod_step hpl hS hlm hbaby H P1 (K'.quiet hd1 (hk .r13 (by simp))) hpc1
      (Deref.derefA2_far hlog (by rw [hmc]; exact hge)) ((hk .rbx (by simp)).trans hbx)
      ((hk .r10 (by simp)).trans h10) ((hk .rbp (by simp)).trans hbp) hstop herr hmode
  all_goals
    have hc2 : bigC.eval env = false := hc.2.1
    rw [hbig] at hc2
    have hlt := of_decide_eq_false hc2
    have hA := Deref.derefA2_hit (p := pOf s0 o1) (o2 := o2) hlog (by rw [hmc]; omega)
    have hc1 : (!(a3C .r10).eval env) = _ := hc.1
    rw [ha3] at hc1
    obtain ⟨P1, hd1⟩ := P.quiet hwf hm1 q1mem q1rsp
    have K1 := K'.quiet hd1 (hm1.regs .r13 _ (q1keep .r13 (by simp)))
  · -- `a3` past `MAX_CELLS`: `OutOfMemory`.
    exact P1.oom hpl hS hbaby hpc1
      (runOp_deref_a3 H.lt1 H.base hA (by rw [hmc]; simpa using hc1)) hstop herr
  · -- The dispatch.
    have h3 : s0.r.fp + o3 < maxCells := by rw [hmc]; simpa using hc1
    exact hmode st1 hpc1 s (b + o2) (atMode H P1 K1 hA (by rw [hmc]; omega) h3
      ((hm1.regs .r14 _ q114).trans ha2) ((hm1.regs .r10 _ q110).trans (a3S_eval h56 h10)))

/-! ## From the pointer -/

/-- **`a2`** (3451): from `AtPtr`, `WildPointer`, `OutOfMemory`, the dispatch (4854) in `AtMode`,
or a stop. -/
theorem prefix_log (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hlm : MemLogMissSpec c.rt c.S) (hbaby : BabyBlocksPos)
    (h0 : OpPre c s0 L (.deref o1 o2 o3 mode) m0) {s : LS} {st : MachineState}
    (A : AtPtr c s0 L m0 o1 o3 mode s st.data) (hpc : st.pc = Host.addrOf (k + 3451))
    {R : MachineState → Prop} (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st)
    (herr : ∀ st, E3.OpErr c k s0 L (.deref o1 o2 o3 mode) m0 st → Eventually (step1 Host.exe) R st)
    (hmode : ∀ st : MachineState, st.pc = Host.addrOf (k + 4854) → ∀ s a2,
      AtMode c s0 L m0 o1 o2 o3 mode a2 s st.data → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  have P := A.pst
  have K' : PKeep c s0 m0 o1 st.data := ⟨A.r13, A.r1⟩
  set p := pOf s0 o1 with hpd
  set env := c.env st.data [] [] (Host.addrOf (k + 7347)).toBitVec with henv
  have hwf : env.WFRo := P.on.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sNone st.data :=
    P.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hwild := wildC_eval (env := env) (p := p) A.r15 (slot_load (o := 96) A.w96)
  obtain ⟨hwP, hLw, ⟨q2mem, q2rsp, q2keep⟩, q2ax, q2cx, q2dx, q2si, q2r12⟩ := ptr_leaves
  refine walk_then hpl hwP hwf ⟨rfl, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- `p`'s upper limbs nonzero: `WildPointer`.
    have hc' : wildC.eval env = true := hc.1
    rw [hwild] at hc'
    have hnb : asBase p = none := by
      unfold asBase
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ by simp [h] at hc')
    exact P.err hpl hS hbaby hLw (by decide) (by decide) (by decide) (al := true) pWildRet
      wildRet_leaves hm1 hpc1 (P.on.slot (w := (40, 8, c.ph.program.toNat)) (by simp [slotWords]))
      (runOp_deref_wild _ _ _ _ _ _ _ _ A.lt hnb) hstop herr
  · -- The home slot past the tags: excluded.
    exact absurd (show (boundC (.reg .rbp)).eval env = true from hc.1)
      (by rw [boundC_false P.on.held.co P.on.l88 P.on.l112]; decide)
  -- `p = pAddr`, a base field element.
  have hc' : wildC.eval env = false := hc.2.1
  rw [hwild] at hc'
  have hz : p.c1 = 0 ∧ p.c2 = 0 := by simpa using hc'
  have hbase : asBase p = some p.c0 := by unfold asBase; exact ite_eq_left_of_eq_true _ _ (eq_true hz)
  have H : PtrCtx c s0 L m0 o1 o2 o3 mode p.c0 := ⟨h0, A.lt, hbase⟩
  set pAddr := p.c0 with hpAddr
  set y := pAddr.lane.toBitVec with hyd
  have hky : kOf y = pAddr := (kOf_eq rfl).symm
  have hy : reg st.data .rbp = y := A.rbp.trans (Modes.lane_ofNat _)
  have hmc : maxCells = 268435456 := rfl
  obtain ⟨P1, hd1⟩ := P.quiet hwf hm1 q2mem q2rsp
  have K1 := K'.quiet hd1 (hm1.regs .r13 _ (q2keep .r13 (by simp)))
  have hk1 : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r15], reg st1.data r = reg st.data r :=
    fun r hr ↦ hm1.regs r _ (q2keep r hr)
  have hco := P.on.held.co
  set co := idxOf s.hm.gh s.mem.g with hcoDef
  have hn : env.load 2 88 8 = BitVec.ofNat 64 co.n := P.on.l88
  have hmask : Modes.maskS.eval env = BitVec.ofNat 64 (co.n - 1) := by
    rw [Modes.maskS_eval (e := co.e) (hn.trans (by rw [hco.pow])), hco.pow]
  have hyE : (Sym.reg .rbp).eval env = y := hy
  have hx1 : s.mem = mReadOf s0 o1 := A.mem
  obtain ⟨hwT, hT0, hT2, hT2cx⟩ := tag_leaves
  obtain ⟨hwL, hL0, hL1, hL3⟩ := slot_leaves
  refine probe (tR := .rsi) (kR := .rbp) (exR := .rdx) (xs := [(.r10, 112)]) hpl hwT hwL hT0
    ⟨hT2, hT2cx⟩ hL0 hL1 hL1 hL3 (fun _ _ h he ↦ small1C_eval h he) (by simp) P1 hpc1
    ((hm1.regs .rax _ q2ax).trans hmask) ((hm1.regs .rcx _ q2cx).trans hn)
    ((hm1.regs .rdx _ q2dx).trans ((shR_eval hco hn _).trans (by rw [hyE])))
    ((hm1.regs .rsi _ q2si).trans P.on.l104)
    ((hm1.regs .r12 _ q2r12).trans ((homeR_eval hco hn _).trans (by rw [hyE])))
    ((hk1 .rbp (by simp)).trans hy) ?_ ?_
  · -- A miss (3634): `GPow::log_miss`.
    intro st2 hpc2 P2 hd2 hk2 hfind
    have K2 := K1.quiet hd2 (hk2 .r13 (by simp))
    have hlog := gLogBelow_miss (bound := maxCells) hfind
    obtain ⟨mw, mrsp, mrdi, mrsi, mrdx, mkeep, hwM, hwR, ⟨r0mem, r0rsp, r0keep⟩, r0r10⟩ :=
      miss_leaves
    set env2 := c.env st2.data [] [] (Host.addrOf (k + 3640)).toBitVec with henv2
    have hwf2 : env2.WFRo := P2.on.env_wf (by simp) (by simp) (by simp)
    have hm2 : Match env2 sNone st2.data :=
      P2.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    refine walk_then hpl hwM hwf2 ⟨rfl, trivial⟩ hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
    have hb2 : env2.regions[2]? = some (c.ma, memBytes) := rfl
    have hrdi : reg st3.data .rdi = c.ma + 48#64 := (hm3.regs .rdi _ mrdi).trans (eval_ptr hb2 48)
    have hk3 : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r15], reg st3.data r = reg st.data r :=
      fun r hr ↦ (hm3.regs r _ (mkeep r hr)).trans ((hk2 r hr).trans (hk1 r hr))
    have hrsi : reg st3.data .rsi = y :=
      (hm3.regs .rsi _ mrsi).trans ((hk2 .rbp (by simp)).trans ((hk1 .rbp (by simp)).trans hy))
    have hrdx : (reg st3.data .rdx).toNat = maxCells := by rw [show reg st3.data .rdx = _ from hm3.regs .rdx _ mrdx]; rfl
    refine P2.memCall hwf2 hm3 mrsp mw hpc3 (hlm s.σ s.hm s.mem s.tb c.ma)
      (fun hP ↦ ⟨hP, hrdi, by rw [hrdx]; decide⟩)
      (x' := { s.mem with g := (s.mem.g.logMiss (kOf y) maxCells).2 })
      (ret' := fun _ m' ↦ ProverX64V3Clmul.Hints.OptU32 m' (s.mem.g.logMiss (kOf y) maxCells).1)
      (fun m' hQ ↦ by rw [hrsi, hrdx] at hQ; exact hQ) hbaby hstop
      fun st4 hpc4 σ' hm' tb' P4 hret hsv hfr ↦ ?_
    have hk4 : ∀ r ∈ [Reg64.rbx, .rbp, .r13], reg st4.data r = reg st.data r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (hsv.1 .rbx rfl).trans (hk3 .rbx (by simp))
      · exact (hsv.1 .rbp rfl).trans (hk3 .rbp (by simp))
      · exact (hsv.1 .r13 rfl).trans (hk3 .r13 (by simp))
    have K4 := PKeep.call P2 K2 hfr ((hk4 .r13 (by simp)).trans
      ((hk2 .r13 (by simp)).trans (hk1 .r13 (by simp))).symm)
    set env4 := c.env st4.data [] [] 0 with henv4
    have hwf4 : env4.WFRo := P4.on.env_wf (by simp) (by simp) (by simp)
    have hm4 : Match env4 sNone st4.data :=
      P4.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    have hnone := noneC_eval (env := env4) hret.1
    have h120 := (P4.loads (ex := []) (ro := []) (ret := 0)).2
    refine walk_then hpl hwR hwf4 ⟨trivial, trivial, trivial⟩ hpc4 hm4
      ⟨fun st5 ⟨hm5, hc, hpc5⟩ ↦ ?_, fun st5 ⟨hm5, hc, hpc5⟩ ↦ ?_, trivial⟩
    all_goals
      obtain ⟨P5, hd5⟩ := P4.quiet hwf4 hm5 r0mem r0rsp
      have hk5 : ∀ r ∈ [Reg64.rax, .rdx, .rbx, .rbp, .r13, .r15], reg st5.data r = reg st4.data r :=
        fun r hr ↦ hm5.regs r _ (r0keep r hr)
      have K5 := K4.quiet hd5 (hk5 .r13 (by simp))
      have h510 : reg st5.data .r10 = BitVec.ofNat 64 o3 := (hm5.regs .r10 _ r0r10).trans h120
      have hc' : noneC.eval env4 = _ := hc.1
      rw [hnone] at hc'
    · -- `None`: the product.
      have h0 : (s.mem.g.logMiss (kOf y) maxCells).1 = none := Option.isNone_iff_eq_none.mp hc'
      rw [h0] at hlog
      exact prod_step hpl hS hlm hbaby H P5 K5 hpc5
        (Deref.derefA2_miss (by rw [← hx1, ← hky]; exact hlog))
        ((hk5 .rbx (by simp)).trans ((hk4 .rbx (by simp)).trans A.rbx)) h510
        ((hk5 .rbp (by simp)).trans ((hk4 .rbp (by simp)).trans hy)) hstop herr hmode
    · -- `Some b`: the `a2` check.
      obtain ⟨b, hb⟩ : ∃ b, (s.mem.g.logMiss (kOf y) maxCells).1 = some b := by
        cases h1 : (s.mem.g.logMiss (kOf y) maxCells).1 with
        | none => rw [h1] at hc'; cases hc'
        | some b => exact ⟨b, rfl⟩
      rw [hb] at hlog
      have hbl : b < maxCells := logMiss_lt hb
      have hdx : (reg st4.data .rdx).setWidth 32 = BitVec.ofNat 32 b := hret.2 b hb
      have hdxN : (reg st5.data .rdx).toNat % 2 ^ 32 = b := by
        have := congrArg BitVec.toNat hdx
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
        rw [hk5 .rdx (by simp), this]
        omega
      exact a2_check hpl hS hlm hbaby H P5 K5 hpc5 (by rw [← hx1, ← hky]; exact hlog) hbl hdxN
        ((hk5 .rbx (by simp)).trans ((hk4 .rbx (by simp)).trans A.rbx)) h510
        ((hk5 .rbp (by simp)).trans ((hk4 .rbp (by simp)).trans hy)) hstop herr hmode
  · -- Found (3643 below `MAX_CELLS`, 4733 past it).
    intro st2 e hpe P2 hd2 hk2 hdx hxs hfind
    have K2 := K1.quiet hd2 (hk2 .r13 (by simp))
    have hlog := gLogBelow_found (bound := maxCells) hfind
    have h210 : reg st2.data .r10 = BitVec.ofNat 64 o3 := hxs (.r10, 112) (by simp) o3 P1.o3
    have hbx : reg st2.data .rbx = reg m0 .rbx :=
      (hk2 .rbx (by simp)).trans ((hk1 .rbx (by simp)).trans A.rbx)
    have hbp : reg st2.data .rbp = y := (hk2 .rbp (by simp)).trans ((hk1 .rbp (by simp)).trans hy)
    rcases hpe with ⟨hpc2, he⟩ | ⟨hpc2, he⟩
    · have he' : e < maxCells := by rw [hmc]; exact he
      simp only [he', ↓reduceIte] at hlog
      exact a2_check hpl hS hlm hbaby H P2 K2 hpc2 (by rw [← hx1, ← hky]; exact hlog)
        (by rw [hmc]; exact he)
        (by rw [hdx, E1.toNat_ofNat_lt (by omega)]; omega) hbx h210 hbp hstop herr hmode
    · have he' : ¬ e < maxCells := by rw [hmc]; omega
      simp only [he', ↓reduceIte] at hlog
      exact prod_step hpl hS hlm hbaby H P2 K2 hpc2
        (Deref.derefA2_miss (by rw [← hx1, ← hky]; exact hlog)) hbx h210 hbp hstop herr hmode

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
