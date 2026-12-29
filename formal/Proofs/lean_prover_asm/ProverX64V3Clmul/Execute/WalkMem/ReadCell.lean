module

public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.ReadStep
public import ProverX64V3Clmul.Execute.WalkMem.ReadEnsure

/-!
# `walk::<Mem>`'s inlined `Machine::read` (x86-64): the whole read of a cell

`On.read_cell` chains a read's two halves: the `ensure` (`On.ensure_step`: `used ≤ a` calls
`Mem::grow`, the cell then in the register `r`) and the read of the covered cell from its store
walk to the push's end (`On.read_step`, in the cell's environment `sCell r`, the page check
`pageLt r` excluded). At the end the loop holds the `Mem` `(x.read a).2.2`; the store leaf's
machine, its environment's loads of the cell (`CellLoads`: the word's three lanes and the count
before the read, the model's `(x.read a).1` and `.2.1`) and what the ensure kept are the caller's,
to name the values the leaf spilled.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Runtime (FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem
open ProverX64V3Clmul.Execute.SegRun (pageCells)
open ProverAsm.Model.Execute (Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem.E2 (putS0)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (sCell)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (pageLt pageLt_eval ensure_cells)

@[expose] public section

/-! ## The model -/

/-- A read's word is the cell's. -/
theorem read_word (x : Mem GPow) (a : Nat) : (x.read a).1 = (x.cells a).word := by
  show ((x.ensure a).cells a).word = _
  rw [ensure_cells]

/-- A read's count is the cell's before it. -/
theorem read_count (x : Mem GPow) (a : Nat) : (x.read a).2.1 = (x.cells a).count := by
  show ((x.ensure a).cells a).count = _
  rw [ensure_cells]

/-- The read of the `Mem` `ensure`d for the cell is the read. -/
theorem read_ensure {x : Mem GPow} {a : Nat} (hu : a < (x.ensure a).used) :
    (x.ensure a).read a = x.read a := by
  unfold Mem.read
  rw [ensure_of_lt' hu]

/-! ## The cell's loads -/

/-- **The cell's loads** in an environment whose region `6` is the cell: the word's lanes (`0`,
`8`, `16`) and the count (`24`, four bytes). -/
def CellLoads [Kraken.Labels] (env : Env) (x : Cell) : Prop :=
  env.load 6 0 8 = BitVec.ofNat 64 x.word.c0.lane.toNat ∧
    env.load 6 8 8 = BitVec.ofNat 64 x.word.c1.lane.toNat ∧
    env.load 6 16 8 = BitVec.ofNat 64 x.word.c2.lane.toNat ∧
    env.load 6 24 4 = BitVec.ofNat 64 x.count

/-! ## The leaves' checks -/

/-- **The ensure's leaves**: the test's (`Sl`, nothing written, RSP `R`, `a` the value `aS` in `r`,
`rs` kept), `Mem::grow`'s call (`SG`: the return address the only write, RDI the `Mem`, RSI `r`,
`r` and `rs` kept) and its return (`SR`: nothing written, RSP `R`, `r` and `rs` kept). -/
def ensureLeafB (r : Reg64) (aS : Sym) (rs : List Reg64) (Sl SG SR : SState) : Bool :=
  decide (Sl.mem = []) && decide (Sl.reg .rsp = some (.ptr 0 8)) && decide (Sl.reg r = some aS) &&
    rs.all (fun x ↦ decide (Sl.reg x = some (.reg x))) &&
    writesWithin SG [(0, 0, 8)] && frameFree false [] [(0, 0, 8)] &&
    decide (SG.reg .rsp = some (.ptr 0 0)) && decide (SG.reg .rdi = some (.ptr 2 0)) &&
    decide (SG.reg .rsi = some (.reg r)) && (r :: rs).all (fun x ↦ decide (SG.reg x = some (.reg x))) &&
    decide (SR.mem = []) && decide (SR.reg .rsp = some (.ptr 0 8)) &&
    (r :: rs).all (fun x ↦ decide (SR.reg x = some (.reg x)))

theorem ensureLeafB_spec {r : Reg64} {aS : Sym} {rs : List Reg64} {Sl SG SR : SState}
    (h : ensureLeafB r aS rs Sl SG SR = true) :
    (Sl.mem = [] ∧ Sl.reg .rsp = some (.ptr 0 8) ∧ Sl.reg r = some aS ∧
      ∀ x ∈ rs, Sl.reg x = some (.reg x)) ∧
    (writesWithin SG [(0, 0, 8)] = true ∧ frameFree false [] [(0, 0, 8)] = true ∧
      SG.reg .rsp = some (.ptr 0 0) ∧ SG.reg .rdi = some (.ptr 2 0) ∧ SG.reg .rsi = some (.reg r) ∧
      ∀ x ∈ r :: rs, SG.reg x = some (.reg x)) ∧
    (SR.mem = [] ∧ SR.reg .rsp = some (.ptr 0 8) ∧ ∀ x ∈ r :: rs, SR.reg x = some (.reg x)) := by
  simp only [ensureLeafB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  exact ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8, h9, h10⟩, ⟨h11, h12, h13⟩⟩

/-- A leaf's registers `rs` hold the given values. -/
def leafRegs (rs : List (Reg64 × Sym)) (S : SState) : Bool :=
  rs.all fun q ↦ decide (S.reg q.1 = some q.2)

theorem leafRegs_spec {rs : List (Reg64 × Sym)} {S : SState} (h : leafRegs rs S = true) :
    ∀ q ∈ rs, S.reg q.1 = some q.2 := by
  simpa [leafRegs] using h

/-- A leaf's frame spills: region `0`'s eight bytes from each offset hold the given value. -/
def leafSpills (ws : List (Nat × Sym)) (S : SState) : Bool :=
  ws.all fun w ↦ (List.range 8).all fun i ↦ decide (findWrite 0 (w.1 + i) S.mem = some (w.2, i))

theorem leafSpills_spec {ws : List (Nat × Sym)} {S : SState} (h : leafSpills ws S = true) :
    ∀ w ∈ ws, ∀ i < 8, findWrite 0 (w.1 + i) S.mem = some (w.2, i) := by
  intro w hw i hi
  have := List.all_eq_true.mp (List.all_eq_true.mp h w hw) i (List.mem_range.mpr hi)
  simpa using this

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat}

/-- The cell's loads in its environment (`cellEx`), the cell covered. -/
theorem On.cellLoads {m : MachineData} (h : On c s L m) {a : Nat} (hpg : a < pageCells * s.mem.pages)
    (ro : List Nat) (ret : BitVec 64) :
    CellLoads (c.env m (E3.cellEx s.hm a) ro ret) (s.mem.cells a) := by
  have hcell := h.held.mem.mem.pages.cell a hpg
  have hb6 := E3.cellEx_base6 (c := c) (s := s) m a ro ret
  refine ⟨E1.load_of_wordAt ?_, E1.load_of_wordAt ?_, E1.load_of_wordAt ?_, E1.load_of_wordAt ?_⟩
  · rw [hb6, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcell.c0
  · rw [hb6]; exact hcell.c1
  · rw [hb6]; exact hcell.c2
  · rw [hb6]; exact hcell.count

/-! ## The read -/

/-- **A cell's read** (see the module doc): from the loop at `s` at `m`, the cell `a` (the value
`aS`) below `2^32`, its count below `u32::MAX`: the ensure (`On.ensure_step`'s walks, `a` copied to
the callee-saved `r`, the callee-saved `rs` kept, `ensureLeafB`), then the store walk from `sCell r` at `i1` whose
leaves pass `readLeafB` (the page check `pageLt r`), `grow_one` and the push (`On.read_step`'s
walks). At `iK`: the loop at the `Mem` `(s.mem.read a).2.2` (the runtime, the `Mem`'s headers and
`TABLE` perhaps the callees'), a step from `m`, the fixed locals kept; a store leaf `S` at `m1`
from the ensure's end `m1'` (headers `hm'`), whose cell loads are the cell's, `rs` and the frame
above `R` as at `m`; the leaf's `keep` and frame above `R` the machine's, `rm` the `Mem`; `m1`
changed the frame from `m1'` only in `lim`. `counts` is written per leaf (`readLeafG`,
`On.read_stepG`). -/
theorem On.read_cellG (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (hgo : ReadsGrowOneSpec c.rt c.S) (hbaby : BabyBlocksPos) {m : MachineData} (h : On c s L m)
    {a : Nat} (ha32 : a < 2 ^ 32) (hcnt : (s.mem.cells a).count + 1 < 2 ^ 32) (hsz : s.mem.unwrittenReads.size < 2 ^ 59)
    {aS : Sym} (haS : aS.eval (c.env m [] [] 0) = BitVec.ofNat 64 a) {r : Reg64}
    (hcr : calleeSaved r = true) {rs : List Reg64} (hcs : ∀ x ∈ rs, calleeSaved x = true)
    {i0 iG jG i1 : Nat} {S0 Sl SG SR : SState}
    (w0 : run code jt [i1, iG] i0 S0 =
      some [⟨[(usedLeS aS, true)], Sl, .at iG⟩, ⟨[(usedLeS aS, false)], Sl, .at i1⟩])
    (hm0 : Match (c.env m [] [] 0) S0 m)
    (wG : run code jt [] iG putS0 = some [⟨[], SG, .call memGrowLabel jG⟩])
    (wR : run code jt [i1] jG putS0 = some [⟨[], SR, .at i1⟩])
    (hens : ensureLeafB r aS rs Sl SG SR = true)
    {cuts : List Nat} {iK iP iO : Nat} {lv : List Leaf} {rl : Reg64} {rm : List Reg64}
    {lim : List (Nat × Nat × Nat)} {tc : Sym} {tm : Leaf → Sym}
    (hwR : run code jt cuts i1 (sCell r) = some lv)
    (hlv : lv.all (readLeafG iK iP iO (.not (pageLt r)) rl rm [] [] lim tc tm) = true)
    (htc : ∀ {env : Env} {u : Nat}, env.load 6 24 4 = BitVec.ofNat 64 u → u + 1 < 2 ^ 32 →
      tc.eval env = BitVec.ofNat 64 (u + 1))
    (htm : ∀ lf ∈ lv, lf.stop ≠ .at 8083 → ∀ {env : Env} {u v : Nat}, CondsOk env lf.conds →
      env.load 6 24 4 = BitVec.ofNat 64 u → u + 1 < 2 ^ 32 →
      env.load 2 760 4 = BitVec.ofNat 64 v → v < 2 ^ 32 →
      (tm lf).eval env = BitVec.ofNat 64 (max v (u + 1)))
    {SO SP : SState} {keep : List Reg64} {ta : Sym}
    (hwO : run code jt [] iO (handlerS [] [] [] []) = some [⟨[], SO, .call u32GrowOneLabel iP⟩])
    (hO : growLeafB rl keep SO = true)
    (hwP : run code jt [iK] iP (pushS rl) = some [⟨[], SP, .at iK⟩])
    (hP : pushLeafB rl keep rm ta SP = true)
    (hta : ∀ (hm' : MemHdrs) (m1' : MachineData) (S : SState) (m1 m' : MachineData)
      (ex : List Region) (ret : BitVec 64),
      (∃ lf ∈ lv, lf.S = S ∧ lf.stop ≠ .at 8083) →
      Match (c.env m1' (E3.cellEx hm' a) [5] 0) S m1 →
      (∀ x ∈ rs, reg m1' x = reg m x) →
      (∀ p, InRange c.R walkFrame p → m1'.dmem.get? p = m.dmem.get? p) →
      (∀ p, InRange (c.R - 8#64) frameBytes p →
        ¬ limW (c.env m1' (E3.cellEx hm' a) [5] 0) lim p → m1.dmem.get? p = m1'.dmem.get? p) →
      (∀ x ∈ keep, reg m' x = reg m1 x) →
      (∀ p, InRange c.R walkFrame p → m'.dmem.get? p = m1.dmem.get? p) →
      ta.eval (c.env m' ex [] ret) = BitVec.ofNat 64 a)
    {R : MachineState → Prop} {F : Prop} (hstop : ∀ st, FailStop F st → Eventually (step1 Host.exe) R st)
    (cont : ∀ (st' : MachineState) (s' : LS) (hm' : MemHdrs) (m1' m1 : MachineData) (S : SState),
      st'.pc = Host.addrOf (k + iK) → s'.mem = (s.mem.read a).2.2 → s'.r = s.r → s'.ks = s.ks →
      s'.es = s.es → s'.rh = s.rh → s'.hk = s.hk →
      On c s' L st'.data → Step c s s' [] m st'.data → KeepsSlots c m st'.data →
      (∃ lf ∈ lv, lf.S = S ∧ lf.stop ≠ .at 8083) →
      Match (c.env m1' (E3.cellEx hm' a) [5] 0) S m1 →
      CellLoads (c.env m1' (E3.cellEx hm' a) [5] 0) (s.mem.cells a) →
      (∀ x ∈ rs, reg m1' x = reg m x) →
      (∀ p, InRange c.R walkFrame p → m1'.dmem.get? p = m.dmem.get? p) →
      (∀ p, InRange (c.R - 8#64) frameBytes p →
        ¬ limW (c.env m1' (E3.cellEx hm' a) [5] 0) lim p → m1.dmem.get? p = m1'.dmem.get? p) →
      (∀ x ∈ keep, reg st'.data x = reg m1 x) → (∀ x ∈ rm, reg st'.data x = c.ma) →
      (∀ p, InRange c.R walkFrame p → st'.data.dmem.get? p = m1.dmem.get? p) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + i0)⟩ := by
  have hnw := h.frame_noWrap
  obtain ⟨hq0, hqG, hqR⟩ := ensureLeafB_spec hens
  refine h.ensure_step hpl hg ha32 haS hcr hcs w0 hm0 wG wR hq0 hqG hqR hstop
    fun st hpc σ' hm' tb' hon hst hlt hr hrs hfr ↦ ?_
  set s1 : LS := { s with σ := σ', mem := s.mem.ensure a, hm := hm', tb := tb' } with hs1
  have H1 := hon.held
  have hpg : a < pageCells * s1.mem.pages := Nat.lt_of_lt_of_le hlt H1.mem.mem.usedLe
  obtain ⟨hwf1, hm1⟩ := hon.cell_match hlt ha32 hr 0
  have hcnt1 : (s1.mem.cells a).count + 1 < 2 ^ 32 := by
    show ((s.mem.ensure a).cells a).count + 1 < 2 ^ 32
    rw [ensure_cells]; exact hcnt
  have hsz1 : s1.mem.unwrittenReads.size < 2 ^ 59 := by
    show (s.mem.ensure a).unwrittenReads.size < _
    rw [ProverAsm.Model.Execute.Mem.reads_ensure]; exact hsz
  -- The page check fails: the page is below the table's length.
  have hpage : (SBool.not (pageLt r)).eval (c.env st.data (E3.cellEx s1.hm a) [5] 0) = false := by
    have hlen : (c.env st.data (E3.cellEx s1.hm a) [5] 0).load 2 16 8 =
        BitVec.ofNat 64 s1.mem.pages := E3.mem_load (o := 16) H1.mem.mem.pages.len
    have hp64 : s1.mem.pages < 2 ^ 64 := by
      have := E1.wordAt_lt H1.mem.mem.pages.len; simpa using this
    show (!(pageLt r).eval _) = false
    rw [pageLt_eval hr ha32 hlen hp64]
    have : a / pageCells < s1.mem.pages := by
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
    simpa using this
  have hloads : CellLoads (c.env st.data (E3.cellEx hm' a) [5] 0) (s.mem.cells a) := by
    have := hon.cellLoads hpg [5] 0
    rwa [show s1.mem.cells a = s.mem.cells a from congrFun (ensure_cells s.mem a) a] at this
  refine hon.read_stepG hpl hgo hbaby hlt ha32 hcnt1 hsz1 hm1 hwR hlv hpage htc htm hwO
    (by rwa [List.append_nil]) hwP hP
    (fun S m1 m' ex ret hlS hmS hl hk hf ↦ hta hm' st.data S m1 m' ex ret hlS hmS hrs hfr hl hk hf)
    hpc rfl hstop
    fun st' s' m1 S hpc' hmem hr' hks hes hrh hhk hon' hstep hkeep hlS hmS hkr hrm _ hfa hfr1 ↦ ?_
  exact cont st' s' hm' st.data m1 S hpc' (hmem.trans (by rw [read_ensure hlt])) hr' hks hes hrh hhk
    hon' (Step.trans h hon hst hstep)
    (fun p hp ↦ (hkeep p hp).trans (hfr p (E3.local_above (hl := false) hnw (.inl hp))))
    hlS hmS hloads hrs hfr hfr1 hkr hrm hfa

/-- **A cell's read** (see the module doc): from the loop at `s` at `m`, the cell `a` (the value
`aS`) below `2^32`, its count below `u32::MAX`: the ensure (`On.ensure_step`'s walks, `a` copied to
the callee-saved `r`, the callee-saved `rs` kept, `ensureLeafB`), then the store walk from `sCell r` at `i1` whose
leaves pass `readLeafB` (the page check `pageLt r`), `grow_one` and the push (`On.read_step`'s
walks). At `iK`: the loop at the `Mem` `(s.mem.read a).2.2` (the runtime, the `Mem`'s headers and
`TABLE` perhaps the callees'), a step from `m`, the fixed locals kept; a store leaf `S` at `m1`
from the ensure's end `m1'` (headers `hm'`), whose cell loads are the cell's, `rs` and the frame
above `R` as at `m`; the leaf's `keep` and frame above `R` the machine's, `rm` the `Mem`; `m1`
changed the frame from `m1'` only in `lim`. `counts` is written as `tm` at every leaf
(`On.read_cellG`'s constant instance). -/
theorem On.read_cell (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (hgo : ReadsGrowOneSpec c.rt c.S) (hbaby : BabyBlocksPos) {m : MachineData} (h : On c s L m)
    {a : Nat} (ha32 : a < 2 ^ 32) (hcnt : (s.mem.cells a).count + 1 < 2 ^ 32) (hsz : s.mem.unwrittenReads.size < 2 ^ 59)
    {aS : Sym} (haS : aS.eval (c.env m [] [] 0) = BitVec.ofNat 64 a) {r : Reg64}
    (hcr : calleeSaved r = true) {rs : List Reg64} (hcs : ∀ x ∈ rs, calleeSaved x = true)
    {i0 iG jG i1 : Nat} {S0 Sl SG SR : SState}
    (w0 : run code jt [i1, iG] i0 S0 =
      some [⟨[(usedLeS aS, true)], Sl, .at iG⟩, ⟨[(usedLeS aS, false)], Sl, .at i1⟩])
    (hm0 : Match (c.env m [] [] 0) S0 m)
    (wG : run code jt [] iG putS0 = some [⟨[], SG, .call memGrowLabel jG⟩])
    (wR : run code jt [i1] jG putS0 = some [⟨[], SR, .at i1⟩])
    (hens : ensureLeafB r aS rs Sl SG SR = true)
    {cuts : List Nat} {iK iP iO : Nat} {lv : List Leaf} {rl : Reg64} {rm : List Reg64}
    {lim : List (Nat × Nat × Nat)} {tc tm : Sym}
    (hwR : run code jt cuts i1 (sCell r) = some lv)
    (hlv : lv.all (readLeafB iK iP iO (.not (pageLt r)) rl rm lim tc tm) = true)
    (htc : ∀ {env : Env} {u : Nat}, env.load 6 24 4 = BitVec.ofNat 64 u → u + 1 < 2 ^ 32 →
      tc.eval env = BitVec.ofNat 64 (u + 1))
    (htm : ∀ {env : Env} {u v : Nat}, env.load 6 24 4 = BitVec.ofNat 64 u → u + 1 < 2 ^ 32 →
      env.load 2 760 4 = BitVec.ofNat 64 v → v < 2 ^ 32 →
      tm.eval env = BitVec.ofNat 64 (max v (u + 1)))
    {SO SP : SState} {keep : List Reg64} {ta : Sym}
    (hwO : run code jt [] iO (handlerS [] [] [] []) = some [⟨[], SO, .call u32GrowOneLabel iP⟩])
    (hO : growLeafB rl keep SO = true)
    (hwP : run code jt [iK] iP (pushS rl) = some [⟨[], SP, .at iK⟩])
    (hP : pushLeafB rl keep rm ta SP = true)
    (hta : ∀ (hm' : MemHdrs) (m1' : MachineData) (S : SState) (m1 m' : MachineData)
      (ex : List Region) (ret : BitVec 64),
      (∃ lf ∈ lv, lf.S = S ∧ lf.stop ≠ .at 8083) →
      Match (c.env m1' (E3.cellEx hm' a) [5] 0) S m1 →
      (∀ x ∈ rs, reg m1' x = reg m x) →
      (∀ p, InRange c.R walkFrame p → m1'.dmem.get? p = m.dmem.get? p) →
      (∀ p, InRange (c.R - 8#64) frameBytes p →
        ¬ limW (c.env m1' (E3.cellEx hm' a) [5] 0) lim p → m1.dmem.get? p = m1'.dmem.get? p) →
      (∀ x ∈ keep, reg m' x = reg m1 x) →
      (∀ p, InRange c.R walkFrame p → m'.dmem.get? p = m1.dmem.get? p) →
      ta.eval (c.env m' ex [] ret) = BitVec.ofNat 64 a)
    {R : MachineState → Prop} {F : Prop} (hstop : ∀ st, FailStop F st → Eventually (step1 Host.exe) R st)
    (cont : ∀ (st' : MachineState) (s' : LS) (hm' : MemHdrs) (m1' m1 : MachineData) (S : SState),
      st'.pc = Host.addrOf (k + iK) → s'.mem = (s.mem.read a).2.2 → s'.r = s.r → s'.ks = s.ks →
      s'.es = s.es → s'.rh = s.rh → s'.hk = s.hk →
      On c s' L st'.data → Step c s s' [] m st'.data → KeepsSlots c m st'.data →
      (∃ lf ∈ lv, lf.S = S ∧ lf.stop ≠ .at 8083) →
      Match (c.env m1' (E3.cellEx hm' a) [5] 0) S m1 →
      CellLoads (c.env m1' (E3.cellEx hm' a) [5] 0) (s.mem.cells a) →
      (∀ x ∈ rs, reg m1' x = reg m x) →
      (∀ p, InRange c.R walkFrame p → m1'.dmem.get? p = m.dmem.get? p) →
      (∀ p, InRange (c.R - 8#64) frameBytes p →
        ¬ limW (c.env m1' (E3.cellEx hm' a) [5] 0) lim p → m1.dmem.get? p = m1'.dmem.get? p) →
      (∀ x ∈ keep, reg st'.data x = reg m1 x) → (∀ x ∈ rm, reg st'.data x = c.ma) →
      (∀ p, InRange c.R walkFrame p → st'.data.dmem.get? p = m1.dmem.get? p) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + i0)⟩ :=
  h.read_cellG hpl hg hgo hbaby ha32 hcnt hsz haS hcr hcs w0 hm0 wG wR hens hwR hlv htc
    (fun _ _ _ {_} {_} {_} _ h1 h2 h3 h4 ↦ htm h1 h2 h3 h4) hwO hO hwP hP hta hstop cont

end

end ProverX64V3Clmul.Execute.WalkMem
