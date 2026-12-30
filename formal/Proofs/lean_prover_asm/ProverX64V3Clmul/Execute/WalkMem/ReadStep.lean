module

public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.ReadPush
public import ProverX64V3Clmul.Execute.WalkMem.Callees
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Bumps

/-!
# `walk::<Mem>`'s inlined `Machine::read` (x86-64): the store walk to the push's end

A handler that reads a covered cell `a` (`execute.rs:674`) runs, from the cell's environment
(`E3.cellEx`: region `5` the page's entry, `6` the cell), a store walk whose leaves are
(`readLeafB`):

- the page past the table (`panic_bounds_check`, 8083), which the caller excludes (`pageC`);
- the cell written (`stC`): the first store (`storeLeafB`), then on at `iK`;
- the cell not written, the unwritten reads' `Vec` with room (`roomC`): the store, then at `iP`
  the push with the length in `rl`;
- the cell not written, the `Vec` full: the store, then at `iO` the walk to
  `RawVec<u32>::grow_one` (`growLeafB`, `ReadsGrowOneSpec`), back at `iP`.

The push (`pushLeafB`, from `pushS rl`) writes the length one more and the slot `a`, then reaches
`iK`. `On.read_step`: at `iK`, the loop at the `Mem` `(x.read a).2.2`, a step from the entry, the
fixed locals kept, the store leaf's registers `keep` and the frame above `R` as the store leaf left
them.

`On.read_stepG` also takes a push that reads the `Mem` through registers `rpm` (`pushSG`; the
not-written store leaves leave the `Mem`'s pointer in them) and restores registers `rv` from frame
slots the not-written store leaves spilled them to (`regSpills`, `pushLeafG`): at `iK` those hold
the store leaf's values.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Runtime (FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells stateCode)
open ProverAsm.Model.Execute (CellState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem.E3.Set (state_eval stateCode_lt stateCode_eq_two)

@[expose] public section

/-! ## The leaves' checks -/

/-- The cell's state byte (`28`) is `written` (`2`). -/
def stC : SBool := .cmp .eq .W8 (.un (.zext .W8) .W32 (.load 6 28 1)) (.lit 2)

/-- The unwritten reads' `Vec` has room: its length (the `Mem`'s `40`) is not its capacity
(`24`). -/
def roomC : SBool := .not (.cmp .eq .W64 (.load 2 40 8) (.load 2 24 8))

/-- **The read's first store** at a leaf: its writes the frame ranges `lim` (`slotFree`, region `0`
only), `counts` and the cell's count and state; the count `tc`, the state `2`, `counts` `tm`; RSP
`R`. -/
def storeLeafB (lim : List (Nat × Nat × Nat)) (tc tm : Sym) (S : SState) : Bool :=
  writesWithin S (lim ++ [(2, 760, 764), (6, 24, 29)]) && slotFree [5] lim &&
    lim.all (fun q ↦ q.1 == 0) &&
    (List.range 4).all (fun i ↦ decide (findWrite 6 (24 + i) S.mem = some (tc, i))) &&
    decide (findWrite 6 28 S.mem = some (.lit 2, 0)) &&
    (List.range 4).all (fun i ↦ decide (findWrite 2 (760 + i) S.mem = some (tm, i))) &&
    decide (S.reg .rsp = some (.ptr 0 8))

/-- **A leaf's registers spilled**: each register `r` of `rv` holds a value its frame slot `o`
(region `0`'s `o + 8`, eight bytes, inside the frame) was written with. -/
def regSpills (rv : List (Reg64 × Nat)) (S : SState) : Bool :=
  rv.all fun q ↦ decide (q.2 + 16 ≤ frameBytes) && match S.reg q.1 with
    | some v => (List.range 8).all fun i ↦ decide (findWrite 0 (q.2 + 8 + i) S.mem = some (v, i))
    | none => false

/-- **The not-written store leaves' extra registers**: `rpm` the `Mem`'s pointer, `rv` spilled
(`regSpills`). -/
def pushRegsB (rpm : List Reg64) (rv : List (Reg64 × Nat)) (S : SState) : Bool :=
  rpm.all (fun r ↦ decide (S.reg r = some (.ptr 2 0))) && regSpills rv S

/-- **A store walk's leaf** (see the module doc), `counts` written as `tm lf` (a store walk that
takes their maximum by a branch writes a different value on each side); the not-written ones with
the unwritten reads' length (the `Mem`'s `40`) in `rl` and `pushRegsB rpm rv`; the written ones
with the `Mem`'s pointer in `rm`. -/
def readLeafG (iK iP iO : Nat) (pageC : SBool) (rl : Reg64) (rm rpm : List Reg64)
    (rv : List (Reg64 × Nat)) (lim : List (Nat × Nat × Nat)) (tc : Sym) (tm : Leaf → Sym)
    (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i =>
    if i = 8083 then decide ((pageC, true) ∈ lf.conds)
    else if i = iK then decide ((stC, true) ∈ lf.conds) && storeLeafB lim tc (tm lf) lf.S &&
      rm.all (fun r ↦ decide (lf.S.reg r = some (.ptr 2 0)))
    else if i = iP then decide ((stC, false) ∈ lf.conds) && decide ((roomC, true) ∈ lf.conds) &&
      storeLeafB lim tc (tm lf) lf.S && decide (lf.S.reg rl = some (.load 2 40 8)) &&
      pushRegsB rpm rv lf.S
    else if i = iO then decide ((stC, false) ∈ lf.conds) && decide ((roomC, false) ∈ lf.conds) &&
      storeLeafB lim tc (tm lf) lf.S && decide (lf.S.reg rl = some (.load 2 40 8)) &&
      pushRegsB rpm rv lf.S
    else false
  | _ => false

/-- **A store walk's leaf**, `counts` written as `tm` at every leaf, no extra push registers
(`readLeafG`'s constant instance). -/
def readLeafB (iK iP iO : Nat) (pageC : SBool) (rl : Reg64) (rm : List Reg64)
    (lim : List (Nat × Nat × Nat)) (tc tm : Sym) (lf : Leaf) : Bool :=
  readLeafG iK iP iO pageC rl rm [] [] lim tc (fun _ ↦ tm) lf

/-- **`grow_one`'s call leaf**: only the return address written, RSP `R - 8`, RDI the unwritten
reads' `Vec` (the `Mem`'s `24`); `rl` and `keep` kept, callee-saved. -/
def growLeafB (rl : Reg64) (keep : List Reg64) (S : SState) : Bool :=
  writesWithin S [(0, 0, 8)] && frameFree false [] [(0, 0, 8)] &&
    decide (S.reg .rsp = some (.ptr 0 0)) && decide (S.reg .rdi = some (.ptr 2 24)) &&
    (rl :: keep).all (fun r ↦ decide (S.reg r = some (.reg r)) && calleeSaved r)

/-- **The push's leaf**: the length (the `Mem`'s `40`) `rl` plus one, the slot (region `5`) `ta`;
RSP `R`; `keep` kept, `rm` the `Mem`'s pointer. -/
def pushLeafB (rl : Reg64) (keep rm : List Reg64) (ta : Sym) (S : SState) : Bool :=
  writesWithin S [(2, 40, 48), (5, 0, 4)] &&
    (List.range 8).all (fun i ↦
      decide (findWrite 2 (40 + i) S.mem = some (.bin .add .W64 (.reg rl) (.lit 1), i))) &&
    (List.range 4).all (fun i ↦ decide (findWrite 5 i S.mem = some (ta, i))) &&
    decide (S.reg .rsp = some (.ptr 0 8)) && keep.all (fun r ↦ decide (S.reg r = some (.reg r))) &&
    rm.all (fun r ↦ decide (S.reg r = some (.ptr 2 0)))

/-- **The push's leaf, registers restored** (`pushLeafB`): each register `r` of `rv` loaded from
its frame slot `o` (region `0`'s `o + 8`). -/
def pushLeafG (rl : Reg64) (keep rm : List Reg64) (rv : List (Reg64 × Nat)) (ta : Sym)
    (S : SState) : Bool :=
  rv.all (fun q ↦ decide (S.reg q.1 = some (.load 0 (q.2 + 8) 8))) && pushLeafB rl keep rm ta S

section
variable {lim : List (Nat × Nat × Nat)} {tc tm : Sym} {S : SState}

theorem storeLeafB_spec (h : storeLeafB lim tc tm S = true) :
    writesWithin S (lim ++ [(2, 760, 764), (6, 24, 29)]) = true ∧ slotFree [5] lim = true ∧
      lim.all (fun q ↦ q.1 == 0) = true ∧
      (∀ i < 4, findWrite 6 (24 + i) S.mem = some (tc, i)) ∧
      findWrite 6 28 S.mem = some (.lit 2, 0) ∧
      (∀ i < 4, findWrite 2 (760 + i) S.mem = some (tm, i)) ∧ S.reg .rsp = some (.ptr 0 8) := by
  simp only [storeLeafB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, h3, fun i hi ↦ ?_, h5, fun i hi ↦ ?_, h7⟩
  · simpa using List.all_eq_true.mp h4 i (List.mem_range.mpr hi)
  · simpa using List.all_eq_true.mp h6 i (List.mem_range.mpr hi)

theorem growLeafB_spec {rl : Reg64} {keep : List Reg64} (h : growLeafB rl keep S = true) :
    writesWithin S [(0, 0, 8)] = true ∧ frameFree false [] [(0, 0, 8)] = true ∧
      S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 2 24) ∧
      ∀ r ∈ rl :: keep, S.reg r = some (.reg r) ∧ calleeSaved r = true := by
  simp only [growLeafB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, fun r hr ↦ by simpa using List.all_eq_true.mp h5 r hr⟩

theorem pushLeafB_spec {rl : Reg64} {keep rm : List Reg64} {ta : Sym}
    (h : pushLeafB rl keep rm ta S = true) :
    writesWithin S [(2, 40, 48), (5, 0, 4)] = true ∧
      (∀ i < 8, findWrite 2 (40 + i) S.mem = some (.bin .add .W64 (.reg rl) (.lit 1), i)) ∧
      (∀ i < 4, findWrite 5 i S.mem = some (ta, i)) ∧ S.reg .rsp = some (.ptr 0 8) ∧
      (∀ r ∈ keep, S.reg r = some (.reg r)) ∧ ∀ r ∈ rm, S.reg r = some (.ptr 2 0) := by
  simp only [pushLeafB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, fun i hi ↦ ?_, fun i hi ↦ ?_, h4, fun r hr ↦ by simpa using List.all_eq_true.mp h5 r hr,
    fun r hr ↦ by simpa using List.all_eq_true.mp h6 r hr⟩
  · simpa using List.all_eq_true.mp h2 i (List.mem_range.mpr hi)
  · simpa using List.all_eq_true.mp h3 i (List.mem_range.mpr hi)

theorem pushLeafG_spec {rl : Reg64} {keep rm : List Reg64} {rv : List (Reg64 × Nat)} {ta : Sym}
    (h : pushLeafG rl keep rm rv ta S = true) :
    (∀ q ∈ rv, S.reg q.1 = some (.load 0 (q.2 + 8) 8)) ∧ pushLeafB rl keep rm ta S = true := by
  simp only [pushLeafG, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h

theorem pushRegsB_spec {rpm : List Reg64} {rv : List (Reg64 × Nat)}
    (h : pushRegsB rpm rv S = true) :
    (∀ r ∈ rpm, S.reg r = some (.ptr 2 0)) ∧ ∀ q ∈ rv, q.2 + 16 ≤ frameBytes ∧
      ∃ v, S.reg q.1 = some v ∧ ∀ i < 8, findWrite 0 (q.2 + 8 + i) S.mem = some (v, i) := by
  simp only [pushRegsB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun q hq ↦ ?_⟩
  unfold regSpills at h2
  have h3 := List.all_eq_true.mp h2 q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨hle, hm⟩ := h3
  refine ⟨hle, ?_⟩
  revert hm
  cases S.reg q.1 with
  | none => simp
  | some v =>
    intro hm
    exact ⟨v, rfl, fun i hi ↦ by simpa using List.all_eq_true.mp hm i (List.mem_range.mpr hi)⟩

end

/-! ## The read -/

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat}

/-- **A covered cell's read, from its store walk to the push's end** (see the module doc): from the
loop at `s` at `m`, the cell `a` below `used` (its count below `u32::MAX`), the store walk from
`Sin` at `i1` in the cell's environment, whose page check `pageC` fails: at `iK` the loop at the
`Mem` `(s.mem.read a).2.2` (the runtime, the `Mem`'s headers and `TABLE` perhaps the callee's), a
step from `m`, the fixed locals kept, the registers `rm` the `Mem`'s pointer, and a store leaf `S` at `m1` whose registers `keep` and frame
above `R` the machine still holds, and whose registers `rv` (restored by the push) the machine
holds; `m1` changed the frame only in `lim`. `counts` is written per leaf (`readLeafG`), `tm lf`
their maximum where the leaf's conditions hold. The push reads the `Mem` through `rpm`, kept
across `grow_one`. -/
theorem On.read_stepG (hpl : Placed ExecuteMem.code k) (hgo : ReadsGrowOneSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {m : MachineData} (h : On c s L m) {a : Nat} (ha : a < s.mem.used)
    (ha32 : a < 2 ^ 32) (hcnt : (s.mem.cells a).count + 1 < 2 ^ 32) (hsz : s.mem.unwrittenReads.size < 2 ^ 59)
    {cuts : List Nat} {i1 iK iP iO : Nat} {Sin : SState} {lv : List Leaf} {pageC : SBool}
    {rl : Reg64} {rm rpm : List Reg64} {rv : List (Reg64 × Nat)} {lim : List (Nat × Nat × Nat)}
    {tc : Sym} {tm : Leaf → Sym}
    (hm : Match (c.env m (E3.cellEx s.hm a) [5] 0) Sin m)
    (hwR : run ExecuteMem.code jt cuts i1 Sin = some lv)
    (hlv : lv.all (readLeafG iK iP iO pageC rl rm rpm rv lim tc tm) = true)
    (hpage : pageC.eval (c.env m (E3.cellEx s.hm a) [5] 0) = false)
    (htc : ∀ {env : Env} {u : Nat}, env.load 6 24 4 = BitVec.ofNat 64 u → u + 1 < 2 ^ 32 →
      tc.eval env = BitVec.ofNat 64 (u + 1))
    (htm : ∀ lf ∈ lv, lf.stop ≠ .at 8083 → ∀ {env : Env} {u v : Nat}, CondsOk env lf.conds →
      env.load 6 24 4 = BitVec.ofNat 64 u → u + 1 < 2 ^ 32 →
      env.load 2 760 4 = BitVec.ofNat 64 v → v < 2 ^ 32 →
      (tm lf).eval env = BitVec.ofNat 64 (max v (u + 1)))
    {SO SP : SState} {keep : List Reg64} {ta : Sym}
    (hwO : run ExecuteMem.code jt [] iO (handlerS [] [] [] []) =
      some [⟨[], SO, .call u32GrowOneLabel iP⟩])
    (hO : growLeafB rl (keep ++ rpm) SO = true)
    (hwP : run ExecuteMem.code jt [iK] iP (pushSG rl rpm) = some [⟨[], SP, .at iK⟩])
    (hP : pushLeafG rl keep rm rv ta SP = true)
    (hta : ∀ (S : SState) (m1 m' : MachineData) (ex : List Region) (ret : BitVec 64),
      (∃ lf ∈ lv, lf.S = S ∧ lf.stop ≠ .at 8083) →
      Match (c.env m (E3.cellEx s.hm a) [5] 0) S m1 →
      (∀ p, InRange (c.R - 8#64) frameBytes p →
        ¬ limW (c.env m (E3.cellEx s.hm a) [5] 0) lim p → m1.dmem.get? p = m.dmem.get? p) →
      (∀ r ∈ keep, reg m' r = reg m1 r) →
      (∀ p, InRange c.R walkFrame p → m'.dmem.get? p = m1.dmem.get? p) →
      ta.eval (c.env m' ex [] ret) = BitVec.ofNat 64 a)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i1)) (hst : st.data = m)
    {R : MachineState → Prop} {F : Prop} (hstop : ∀ st, FailStop F st → Eventually (step1 Host.exe) R st)
    (cont : ∀ (st' : MachineState) (s' : LS) (m1 : MachineData) (S : SState),
      st'.pc = Host.addrOf (k + iK) → s'.mem = (s.mem.read a).2.2 → s'.r = s.r → s'.ks = s.ks →
      s'.es = s.es → s'.rh = s.rh → s'.hk = s.hk →
      On c s' L st'.data → Step c s s' [] m st'.data → KeepsSlots c m st'.data →
      (∃ lf ∈ lv, lf.S = S ∧ lf.stop ≠ .at 8083) → Match (c.env m (E3.cellEx s.hm a) [5] 0) S m1 →
      (∀ r ∈ keep, reg st'.data r = reg m1 r) → (∀ r ∈ rm, reg st'.data r = c.ma) →
      (∀ q ∈ rv, reg st'.data q.1 = reg m1 q.1) →
      (∀ p, InRange c.R walkFrame p → st'.data.dmem.get? p = m1.dmem.get? p) →
      (∀ p, InRange (c.R - 8#64) frameBytes p →
        ¬ limW (c.env m (E3.cellEx s.hm a) [5] 0) lim p → m1.dmem.get? p = m.dmem.get? p) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := h.held
  have hnwF := h.frame_noWrap
  have hpg : a < pageCells * s.mem.pages := Nat.lt_of_lt_of_le ha H.mem.mem.usedLe
  set env := c.env m (E3.cellEx s.hm a) [5] 0 with henv
  have hwf : env.WFRo := E3.On.cell_wf h hpg 0
  have hb6 := E3.cellEx_base6 (c := c) (s := s) m a [5] 0
  have hcell := H.mem.mem.pages.cell a hpg
  -- The conditions' values: the state byte, the `Vec`'s room.
  have hld28 : env.load 6 28 1 = BitVec.ofNat 64 (stateCode (s.mem.cells a).state) := by
    apply E1.load_of_wordAt; rw [hb6]; exact hcell.state
  have hstE : stC.eval env = decide (stateCode (s.mem.cells a).state = 2) :=
    state_eval hld28 (stateCode_lt _) (by decide)
  have hrd := H.mem.reads
  have hl40 : env.load 2 40 8 = BitVec.ofNat 64 s.mem.unwrittenReads.size := by
    have := hrd.1.2.2.1
    rw [show c.ma + 24#64 + 16#64 = c.ma + BitVec.ofNat 64 40 by rw [BitVec.add_assoc]; rfl] at this
    exact E3.mem_load this
  have hl24 : env.load 2 24 8 = BitVec.ofNat 64 s.hm.rd.cap.toNat := E3.mem_load hrd.1.1
  have hszle : s.mem.unwrittenReads.size ≤ s.hm.rd.cap.toNat := hrd.1.2.2.2
  have hroomE : roomC.eval env = !decide (s.mem.unwrittenReads.size = s.hm.rd.cap.toNat) := by
    show (!CmpOp.apply .eq .W64 (env.load 2 40 8) (env.load 2 24 8)) = _
    rw [hl40, hl24]
    congr 1
    simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj,
      E1.toNat_ofNat_lt (by have := s.hm.rd.cap.isLt; omega), E1.toNat_ofNat_lt s.hm.rd.cap.isLt]
  -- The `Mem` after the read, from the one between its stores.
  have hW : (s.mem.cells a).state = .written → readMid s.mem a = (s.mem.read a).2.2 := fun hw ↦ by
    rw [read_eq_readMid ha, ite_eq_left hw]; rfl
  have hNW : (s.mem.cells a).state ≠ .written →
      { readMid s.mem a with unwrittenReads := (readMid s.mem a).unwrittenReads.push a } =
        (s.mem.read a).2.2 := fun hw ↦ by
    rw [read_eq_readMid ha, ite_eq_right hw]; rfl
  obtain ⟨gw, gfree, grsp, grdi, gregs⟩ := growLeafB_spec hO
  obtain ⟨prv, hPB⟩ := pushLeafG_spec hP
  obtain ⟨pw, pwl, pws, prsp, pregs, pma⟩ := pushLeafB_spec hPB
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  -- The store, from a leaf: `On` at `readMid`.
  have store : ∀ {lf : Leaf} {m1 : MachineData}, lf ∈ lv → lf.stop ≠ .at 8083 →
      CondsOk env lf.conds → Match env lf.S m1 → storeLeafB lim tc (tm lf) lf.S = true →
      On c { s with mem := readMid s.mem a } L m1 ∧
        Step c s { s with mem := readMid s.mem a } [] m m1 ∧ KeepsSlots c m m1 ∧
        ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ limW env lim p →
          m1.dmem.get? p = m.dmem.get? p := fun hlf hne hc hm1 hb ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := storeLeafB_spec hb
    exact h.read_leaf ha hcnt hm1 h7 h1 h2 h3 h4 htc h5 h6 (htm _ hlf hne hc)
  -- The push, from `iP` at the state `s2` (the `Mem` `readMid`), the length in `rl`.
  have push : ∀ {S : SState} {m1 : MachineData} (s2 : LS) (st2 : MachineState),
      (∃ lf ∈ lv, lf.S = S ∧ lf.stop ≠ .at 8083) → Match env S m1 →
      (∀ r ∈ rpm, S.reg r = some (.ptr 2 0)) →
      (∀ q ∈ rv, q.2 + 16 ≤ frameBytes ∧
        ∃ v, S.reg q.1 = some v ∧ ∀ i < 8, findWrite 0 (q.2 + 8 + i) S.mem = some (v, i)) →
      (∀ p, InRange (c.R - 8#64) frameBytes p → ¬ limW env lim p →
        m1.dmem.get? p = m.dmem.get? p) →
      (s.mem.cells a).state ≠ .written → s2.mem = readMid s.mem a → s2.r = s.r → s2.ks = s.ks →
      s2.es = s.es → s2.rh = s.rh → s2.hk = s.hk → On c s2 L st2.data →
      Step c s s2 [] m st2.data → KeepsSlots c m st2.data → st2.pc = Host.addrOf (k + iP) →
      reg st2.data rl = BitVec.ofNat 64 s.mem.unwrittenReads.size →
      s.mem.unwrittenReads.size < s2.hm.rd.cap.toNat →
      (∀ r ∈ keep, reg st2.data r = reg m1 r) → (∀ x ∈ rpm, reg st2.data x = c.ma) →
      (∀ p, InRange c.R walkFrame p → st2.data.dmem.get? p = m1.dmem.get? p) →
      Eventually (step1 Host.exe) R st2 := by
    intro S m1 s2 st2 hlS hm1 hSp hSv hfr1 hnw hs2 hr hks hes hrh hhk hon2 hstep2 hkeep2 hpc2 hrl hlt
      hkr hrpm2 hfa
    have hsz : s2.mem.unwrittenReads.size = s.mem.unwrittenReads.size := by rw [hs2]; rfl
    obtain ⟨hwf2, hm2⟩ := hon2.push_env (hsz ▸ hlt) 0 (r := rl) (hsz ▸ hrl) (rpm := rpm) hrpm2
    refine walk_then hpl hwP hwf2 ⟨trivial, trivial⟩ hpc2 hm2
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
    have htl : (Sym.bin .add .W64 (.reg rl) (.lit 1)).eval
        (c.env st2.data [(pushSlot s2.hm.rd s2.mem.unwrittenReads.size, 4)] [] 0) =
        BitVec.ofNat 64 (s2.mem.unwrittenReads.size + 1) := by
      show BinOp.apply .add .W64 (reg st2.data rl) (BitVec.ofNat 64 1) = _
      rw [hrl, ← hsz]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.ofNat_add]
    obtain ⟨hon3, hstep3, hfr3⟩ := hon2.push_leaf (hsz ▸ hlt) ha32 hm3 hwf2 prsp pw pwl htl pws
      (hta S m1 st2.data _ 0 hlS hm1 hfr1 hkr hfa)
    have hr3 : ∀ r ∈ keep, reg st3.data r = reg st2.data r := fun r hr ↦ hm3.regs r _ (pregs r hr)
    refine cont st3 { s2 with mem := { s2.mem with unwrittenReads := s2.mem.unwrittenReads.push a } }
      m1 S hpc3 (by rw [hs2]; exact hNW hnw) hr hks hes hrh hhk hon3
      (Step.trans h hon2 hstep2 hstep3)
      (fun p hp ↦ (hfr3 p (local_inFrame hnwF (hl := false) (.inl hp))).trans (hkeep2 p hp)) hlS hm1
      (fun r hr ↦ (hr3 r hr).trans (hkr r hr)) (fun r hr ↦ E4.Deref.Tail.reg_ma hm3 (pma r hr))
      (fun q hq ↦ ?_)
      (fun p hp ↦ (hfr3 p (E2.frame_of_walk hnwF hp)).trans (hfa p hp)) hfr1
    -- A register the push restored: its slot, which the store leaf wrote and the push kept.
    obtain ⟨hle, v, hv, hw⟩ := hSv q hq
    have hW1 := E3.wordAt_of_write hm1 hb0 (o := q.2 + 8) (n := 8) (by omega) hw
      (lt_of_lt_of_eq (v.eval env).isLt (by norm_num))
    rw [show c.R - 8#64 + BitVec.ofNat 64 (q.2 + 8) = c.slot q.2 by
      simpa using (c.slot_add q.2 0).symm] at hW1
    have hW2 : WordAt st2.data.dmem (c.slot q.2) 8 (v.eval env).toNat :=
      wordAt_keep hW1 fun p hp ↦ hfa p (E3.slot_above hnwF (by omega) (by decide) hp)
    show st3.data.regs.get64 q.1 = _
    rw [hm3.regs q.1 _ (prv q hq)]
    show (c.env st2.data [(pushSlot s2.hm.rd s2.mem.unwrittenReads.size, 4)] [] 0).load 0
      (q.2 + 8) 8 = _
    rw [E3.slot_load hW2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact (hm1.regs q.1 _ hv).symm
  subst hst
  have hat : ∀ lf ∈ lv, ∃ i, lf.stop = .at i := fun lf hlf ↦ by
    have hb := List.all_eq_true.mp hlv lf hlf
    unfold readLeafG at hb
    revert hb; cases lf.stop <;> simp
  refine walk_cases hpl hwR hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_
  · obtain ⟨i, hs⟩ := hat lf hlf
    rw [hs]; trivial
  have hb := List.all_eq_true.mp hlv lf hlf
  unfold readLeafG at hb
  obtain ⟨i, hs⟩ := hat lf hlf
  · rw [hs] at hb hpc1
    dsimp only at hb
    have hlS : i ≠ 8083 → ∃ lf' ∈ lv, lf'.S = lf.S ∧ lf'.stop ≠ .at 8083 := fun hi ↦
      ⟨lf, hlf, rfl, by rw [hs]; simpa using hi⟩
    split_ifs at hb with h1 h2 h3 h4 <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    · -- The page past the table: excluded.
      have hp : pageC.eval env = true := mem_of_allOf hc1 hb
      rw [hpage] at hp
      exact absurd hp (by decide)
    · -- Written: on to `iK`.
      subst h2
      obtain ⟨⟨hcw, hb⟩, hrm⟩ := hb
      have hw : (s.mem.cells a).state = .written := by
        have := (mem_of_allOf hc1 hcw).symm.trans hstE
        exact (stateCode_eq_two _).1 (of_decide_eq_true this.symm)
      obtain ⟨hon1, hstep1, hkeep1, hfr1⟩ := store hlf (by rw [hs]; simpa using h1) hc1 hm1 hb
      exact cont st1 { s with mem := readMid s.mem a } st1.data lf.S hpc1 (hW hw) rfl rfl rfl rfl rfl hon1 hstep1 hkeep1
        (hlS h1) hm1 (fun _ _ ↦ rfl)
        (fun r hr ↦ E4.Deref.Tail.reg_ma hm1 (by simpa using List.all_eq_true.mp hrm r hr))
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hfr1
    · -- Not written, the `Vec` with room: the push.
      subst h3
      obtain ⟨⟨⟨⟨hcw, hcr⟩, hb⟩, hrl⟩, hpr⟩ := hb
      obtain ⟨hSp, hSv⟩ := pushRegsB_spec hpr
      have hnw : (s.mem.cells a).state ≠ .written := fun hw ↦ by
        have := (mem_of_allOf hc1 hcw).symm.trans hstE
        rw [(stateCode_eq_two _).2 hw] at this
        exact absurd this (by decide)
      have hne : s.mem.unwrittenReads.size ≠ s.hm.rd.cap.toNat := by
        have := (mem_of_allOf hc1 hcr).symm.trans hroomE
        simpa using this
      obtain ⟨hon1, hstep1, hkeep1, hfr1⟩ := store hlf (by rw [hs]; simpa using h1) hc1 hm1 hb
      exact push { s with mem := readMid s.mem a } st1 (hlS h1) hm1 hSp hSv hfr1 hnw rfl rfl rfl rfl rfl rfl hon1 hstep1 hkeep1 hpc1
        ((hm1.regs rl _ hrl).trans hl40) (by show _ < s.hm.rd.cap.toNat; omega)
        (fun _ _ ↦ rfl) (fun x hx ↦ E4.Deref.Tail.reg_ma hm1 (hSp x hx)) (fun _ _ ↦ rfl)
    · -- Not written, the `Vec` full: `grow_one`, then the push.
      subst h4
      obtain ⟨⟨⟨⟨hcw, hcr⟩, hb⟩, hrl⟩, hpr⟩ := hb
      obtain ⟨hSp, hSv⟩ := pushRegsB_spec hpr
      have hnw : (s.mem.cells a).state ≠ .written := fun hw ↦ by
        have := (mem_of_allOf hc1 hcw).symm.trans hstE
        rw [(stateCode_eq_two _).2 hw] at this
        exact absurd this (by decide)
      have he : s.mem.unwrittenReads.size = s.hm.rd.cap.toNat := by
        have := (mem_of_allOf hc1 hcr).symm.trans hroomE
        simpa using this
      obtain ⟨hon1, hstep1, hkeep1, hfr1⟩ := store hlf (by rw [hs]; simpa using h1) hc1 hm1 hb
      set s1 : LS := { s with mem := readMid s.mem a } with hs1
      set env1 := c.env st1.data [] [] (Host.addrOf (k + iP)).toBitVec with henv1
      have hwf1 : env1.WFRo := hon1.env_wf (by simp) (by simp) (by simp)
      have hm1' : Match env1 (handlerS [] [] [] []) st1.data :=
        hon1.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
      refine walk_then hpl hwO hwf1 ⟨rfl, trivial⟩ hpc1 hm1' ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
      have hb2 : env1.regions[2]? = some (c.ma, memBytes) := rfl
      have hrdi : reg st2.data .rdi = c.ma + 24#64 := by
        show st2.data.regs.get64 .rdi = _
        rw [hm2.regs .rdi _ grdi]
        exact eval_ptr hb2 24
      have hr2 : ∀ r ∈ rl :: (keep ++ rpm), reg st2.data r = reg st1.data r := fun r hr ↦
        hm2.regs r _ (gregs r hr).1
      have hsz1 : s1.mem.unwrittenReads.size = s.mem.unwrittenReads.size := rfl
      refine hon1.memCall_leaf (k := k) hwf1 hm2 grsp gw (hl := false) gfree hpc2
        ((hgo s1.σ s1.hm s1.mem s1.tb c.ma).at _) (fun hP ↦ ⟨hP, hrdi, hsz1.trans he, hsz1 ▸ hsz⟩)
        (ret' := fun x' eb hm' _ ↦ x' = s1.mem ∧ eb = [] ∧
          s1.mem.unwrittenReads.size < hm'.rd.cap.toNat)
        (fun m' hQ ↦ ⟨s1.mem, [], hQ.ret_mono fun _ _ hr ↦ ⟨rfl, rfl, hr⟩⟩) (Wc := fun _ ↦ False)
        (fun _ hp ↦ hp.elim) hbaby (FailStop.onAbort hstop)
        fun st3 hpc3 x' eb σ' hm' tb' hon3 hstep3 hret hkeep3 hsv hfr3 hs3 ↦ ?_
      obtain ⟨rfl, rfl, hlt⟩ := hret
      have hcs : ∀ r ∈ rl :: (keep ++ rpm), reg st3.data r = reg st1.data r := fun r hr ↦
        (hsv.1 r (gregs r hr).2).trans (hr2 r hr)
      have hfa : ∀ p, InRange c.R walkFrame p → st3.data.dmem.get? p = st1.data.dmem.get? p :=
        fun p hp ↦ (hfr3 p hp id).trans (hs3 p (E3.not_leafW_ret hnwF hp))
      exact push { s1 with σ := σ', mem := s1.mem, hm := hm', tb := tb' } st3 (hlS h1) hm1 hSp hSv
        hfr1 hnw rfl rfl rfl rfl rfl rfl hon3
        (Step.trans h hon1 hstep1 hstep3)
        (fun p hp ↦ (hfa p (E3.local_above (hl := false) hnwF (.inl hp))).trans (hkeep1 p hp)) hpc3
        ((hcs rl List.mem_cons_self).trans ((hm1.regs rl _ hrl).trans hl40)) hlt
        (fun r hr ↦ hcs r (List.mem_cons_of_mem _ (List.mem_append_left _ hr)))
        (fun x hx ↦ (hcs x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))).trans
          (E4.Deref.Tail.reg_ma hm1 (hSp x hx))) hfa

/-- **A covered cell's read, from its store walk to the push's end** (see the module doc): from the
loop at `s` at `m`, the cell `a` below `used` (its count below `u32::MAX`), the store walk from
`Sin` at `i1` in the cell's environment, whose page check `pageC` fails: at `iK` the loop at the
`Mem` `(s.mem.read a).2.2` (the runtime, the `Mem`'s headers and `TABLE` perhaps the callee's), a
step from `m`, the fixed locals kept, the registers `rm` the `Mem`'s pointer, and a store leaf `S` at `m1` whose registers `keep` and frame
above `R` the machine still holds; `m1` changed the frame only in `lim`. `counts` is written as
`tm` at every leaf (`On.read_stepG`'s constant instance). -/
theorem On.read_step (hpl : Placed ExecuteMem.code k) (hgo : ReadsGrowOneSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {m : MachineData} (h : On c s L m) {a : Nat} (ha : a < s.mem.used)
    (ha32 : a < 2 ^ 32) (hcnt : (s.mem.cells a).count + 1 < 2 ^ 32) (hsz : s.mem.unwrittenReads.size < 2 ^ 59)
    {cuts : List Nat} {i1 iK iP iO : Nat} {Sin : SState} {lv : List Leaf} {pageC : SBool}
    {rl : Reg64} {rm : List Reg64} {lim : List (Nat × Nat × Nat)} {tc tm : Sym}
    (hm : Match (c.env m (E3.cellEx s.hm a) [5] 0) Sin m)
    (hwR : run ExecuteMem.code jt cuts i1 Sin = some lv)
    (hlv : lv.all (readLeafB iK iP iO pageC rl rm lim tc tm) = true)
    (hpage : pageC.eval (c.env m (E3.cellEx s.hm a) [5] 0) = false)
    (htc : ∀ {env : Env} {u : Nat}, env.load 6 24 4 = BitVec.ofNat 64 u → u + 1 < 2 ^ 32 →
      tc.eval env = BitVec.ofNat 64 (u + 1))
    (htm : ∀ {env : Env} {u v : Nat}, env.load 6 24 4 = BitVec.ofNat 64 u → u + 1 < 2 ^ 32 →
      env.load 2 760 4 = BitVec.ofNat 64 v → v < 2 ^ 32 →
      tm.eval env = BitVec.ofNat 64 (max v (u + 1)))
    {SO SP : SState} {keep : List Reg64} {ta : Sym}
    (hwO : run ExecuteMem.code jt [] iO (handlerS [] [] [] []) =
      some [⟨[], SO, .call u32GrowOneLabel iP⟩])
    (hO : growLeafB rl keep SO = true)
    (hwP : run ExecuteMem.code jt [iK] iP (pushS rl) = some [⟨[], SP, .at iK⟩])
    (hP : pushLeafB rl keep rm ta SP = true)
    (hta : ∀ (S : SState) (m1 m' : MachineData) (ex : List Region) (ret : BitVec 64),
      (∃ lf ∈ lv, lf.S = S ∧ lf.stop ≠ .at 8083) →
      Match (c.env m (E3.cellEx s.hm a) [5] 0) S m1 →
      (∀ p, InRange (c.R - 8#64) frameBytes p →
        ¬ limW (c.env m (E3.cellEx s.hm a) [5] 0) lim p → m1.dmem.get? p = m.dmem.get? p) →
      (∀ r ∈ keep, reg m' r = reg m1 r) →
      (∀ p, InRange c.R walkFrame p → m'.dmem.get? p = m1.dmem.get? p) →
      ta.eval (c.env m' ex [] ret) = BitVec.ofNat 64 a)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i1)) (hst : st.data = m)
    {R : MachineState → Prop} {F : Prop} (hstop : ∀ st, FailStop F st → Eventually (step1 Host.exe) R st)
    (cont : ∀ (st' : MachineState) (s' : LS) (m1 : MachineData) (S : SState),
      st'.pc = Host.addrOf (k + iK) → s'.mem = (s.mem.read a).2.2 → s'.r = s.r → s'.ks = s.ks →
      s'.es = s.es → s'.rh = s.rh → s'.hk = s.hk →
      On c s' L st'.data → Step c s s' [] m st'.data → KeepsSlots c m st'.data →
      (∃ lf ∈ lv, lf.S = S ∧ lf.stop ≠ .at 8083) → Match (c.env m (E3.cellEx s.hm a) [5] 0) S m1 →
      (∀ r ∈ keep, reg st'.data r = reg m1 r) → (∀ r ∈ rm, reg st'.data r = c.ma) →
      (∀ p, InRange c.R walkFrame p → st'.data.dmem.get? p = m1.dmem.get? p) →
      (∀ p, InRange (c.R - 8#64) frameBytes p →
        ¬ limW (c.env m (E3.cellEx s.hm a) [5] 0) lim p → m1.dmem.get? p = m.dmem.get? p) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  h.read_stepG (rpm := []) (rv := []) hpl hgo hbaby ha ha32 hcnt hsz hm hwR hlv hpage htc
    (fun _ _ _ {_} {_} {_} _ h1 h2 h3 h4 ↦ htm h1 h2 h3 h4) hwO (by rwa [List.append_nil]) hwP hP
    hta hpc hst hstop
    fun st' s' m1 S a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 _ a15 a16 ↦
      cont st' s' m1 S a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16

end

end ProverX64V3Clmul.Execute.WalkMem
