module

public import ProverX64V3Clmul.Execute.WalkMem.Fails
public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.ReadWalks
public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Entry
public import ProverX64V3Clmul.Execute.WalkMem.ReadCell
public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.Body
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutProof
public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.KCounts
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the 17 reads

From the cells done (3736, `CellsDone`), the handler reads the 17 cells in turn (`Machine::read`
inlined, R13 the `Mem`): read `j` covers its cell (`On.ensure_stepG`), stores its count and state
and pushes it on the unwritten reads where it was not written (`On.read_stepG`), then tests the
word's top limb (`after_walk`): nonzero, `ExecError::new` for `KeccakInput` and the error exit
(`fault_exitG`, the model's `keccakReads` failing, `runOp_keccak_reads_error`); else the
two low limbs to `144(%rsp) + 16 j`, the count to `2208(%rsp) + 4 j`, and on.

`ReadLoop … j`: at read `j`, the `Mem` after the first `j` reads (`readsAll`), their words' top
limbs zero and their low limbs and counts in the frame, the row's other counts zero. `read_step`
takes one read; `reads_ok` goes from `OpPre` to `ReadLoop … 17` at `keccak_input`'s call (4151), or
to `OpPost`'s error branch. `ReadLoop.cn`: after the 17 reads the row's 30 counts' slots hold the
reads' counts (`rcOf`), then zeros; `keccak_rowCounts`: the row's counts are those, then the written
cells' (`readCountsN` from the counts after the reads).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Pre

open ProverX64V3Clmul.Runtime (FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3 (slot_load wordAt_of_write)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (pageLt pageLt_eval ensure_cells reg_kept reg_ma)
open ProverX64V3Clmul.Execute.WalkMem.E5 (readsAll readsAll_length readsAll_take_succ keccakReads_err
  runOp_keccak_reads_error keccakCellAt_ok)
open ProverX64V3Clmul.Execute.SegRun (pageCells)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Model.Execute (Op maxCells keccakOffsets Mem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (KeccakFlags)
open LeanVM.Parameters (K)
open ProverAsm.Model.Trace (rowCounts readCountsN countsOf)

@[expose] public section

/-! ## The values the reads' walks compute -/

section
variable [Kraken.Labels] {env : Env}

/-- **The top limb's test**: RDI the limb `x`, `topC` is `x ≠ 0`. -/
theorem topC_eval {x : K} (h : env.regs .rdi = BitVec.ofNat 64 x.lane.toNat) :
    topC.eval env = decide (x ≠ 0) := by
  show (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.regs .rdi) (env.regs .rdi))
    (BitVec.ofNat 64 0))) = _
  have key : (BitVec.ofNat 64 x.lane.toNat == BitVec.ofNat 64 0) = decide (x = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, E3.Jump.K_eq_zero_iff]
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.lane.toNat_lt] at this
    · intro he
      rw [he]
  rw [h]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [key]
  simp

/-- **`counts`' new value at a store leaf** (`tmK`): the count one more where `gtC`, else
`counts`; either way their maximum. -/
theorem tmK_eval {lf : Leaf} {u v : Nat}
    (hg : (gtC, true) ∈ lf.conds ∨ (gtC, false) ∈ lf.conds) (hc : CondsOk env lf.conds)
    (h : env.load 6 24 4 = BitVec.ofNat 64 u) (hu : u + 1 < 2 ^ 32)
    (hv : env.load 2 760 4 = BitVec.ofNat 64 v) (hv32 : v < 2 ^ 32) :
    (tmK lf).eval env = BitVec.ofNat 64 (max v (u + 1)) := by
  have hm := E3.Set.maxS_eval h hu hv hv32
  have hcn := E3.Set.cntS_eval h hu
  unfold tmK
  split_ifs with ht
  · have hg' : gtC.eval env = true := E2.cond_of hc ht
    have e1 : E3.Set.maxS.eval env = (Sym.un .trunc .W32 E3.Set.cntS).eval env := by
      show UnOp.apply _ _ (if gtC.eval env then _ else _) = _
      rw [hg']
      rfl
    exact hcn.trans ((E3.Jump.truncS_eval hcn (by omega)).symm.trans (e1.symm.trans hm))
  · have hg' : gtC.eval env = false := by
      rcases hg with h1 | h1
      · exact absurd h1 ht
      · exact E2.cond_of hc h1
    have e2 : E3.Set.maxS.eval env = (Sym.un .trunc .W32 (.load 2 760 4)).eval env := by
      show UnOp.apply _ _ (if gtC.eval env then _ else _) = _
      rw [hg']
      rfl
    exact hv.trans ((E3.Jump.truncS_eval (t := .load 2 760 4) hv hv32).symm.trans (e2.symm.trans hm))

end

/-- A store leaf's values (`storeFacts`). -/
theorem storeFacts_spec {S : SState} (h : storeFacts S = true) :
    S.reg .rbx = some (.reg .rbx) ∧ S.reg .r14 = some (.reg .r14) ∧
      S.reg .r15 = some (.reg .r15) ∧ S.reg .r12 = some (.load 6 24 4) ∧
      S.reg .rdi = some (.load 6 16 8) ∧
      (∀ i < 8, findWrite 0 (120 + i) S.mem = some (.load 6 0 8, i)) ∧
      (∀ i < 8, findWrite 0 (128 + i) S.mem = some (.load 6 8 8, i)) := by
  simp only [storeFacts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- An element of `l ++ [x]`: one of `l`, or `x` at `l`'s length. -/
theorem getElem?_snoc {α : Type} {l : List α} {x p : α} {i : Nat} (h : (l ++ [x])[i]? = some p) :
    l[i]? = some p ∨ (i = l.length ∧ p = x) := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · left
    rwa [List.getElem?_append_left hi] at h
  · right
    rw [List.getElem?_append_right hi] at h
    rcases Nat.lt_or_ge (i - l.length) 1 with h1 | h1
    · rw [show i - l.length = 0 by omega] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      exact ⟨by omega, h.symm⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at h
      cases h

/-! ## The loop's state -/

/-- The 17 cells read, in order. -/
def kcells (offs : List Nat) (fp : Nat) : List Nat := (List.range 17).map (cellOf offs fp)

theorem kcells_length (offs : List Nat) (fp : Nat) : (kcells offs fp).length = 17 := by
  simp [kcells]

theorem kcells_get (offs : List Nat) (fp : Nat) {j : Nat} (hj : j < (kcells offs fp).length) :
    (kcells offs fp)[j] = cellOf offs fp j := by
  simp [kcells]

/-- The iteration's words the reads keep: the pc (`20`, `80`, `432`), the step count (`1232`),
`fp` (`48`), the program (`72`), the bytecode count (`1264`). The reads' store spills over `128`
and `136`. -/
def kWords (c : Ctx) (s0 : LS) : List (Nat × Nat × Nat) :=
  [(20, 4, s0.r.pc), (80, 4, s0.r.pc), (432, 8, s0.r.pc), (1232, 8, s0.r.steps), (48, 8, s0.r.fp),
    (72, 8, c.ph.program.toNat), (1264, 8, s0.r.bytecodeCount s0.r.pc - 1)]

/-- The iteration's words lie below `120` or from `432` to `1280`, off the reads' spills and
stores. -/
theorem kWords_lay (c : Ctx) (s0 : LS) : ∀ w ∈ kWords c s0,
    (w.1 + 8 + w.2.1 ≤ 120 ∨ 432 ≤ w.1 + 8) ∧ 0 < w.2.1 ∧ w.1 + 8 + w.2.1 ≤ 1280 := by
  intro w hw
  simp only [kWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

variable [Host] {k : Nat} {c : Ctx} {L : Nat}

/-- **At read `j`** (3736; after the last, `keccak_input`'s call at 4151), the op entered at `m0`
in `s0`: the loop at `s`, a step from `s0`, the fixed locals kept, the run, the Keccak states, the
rows and the lanes as at the entry; the iteration's words (`kWords`), the entry's slots, the 17
cells at `2336 + 4 i` and in range, `out`, the placed byte; the `Mem` after the first `j` reads,
their words' top limbs zero, their low limbs at `144 + 16 i` and `152 + 16 i`, their counts at
`2208 + 4 i`, the row's other counts' slots zero; the counts below `30 steps + j`; R15 `4 j`, R14
`272 - 16 j`, R13 the `Mem`. -/
structure ReadLoop (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (offs : List Nat)
    (f : KeccakFlags) (pb out j : Nat) (s : LS) (m : MachineData) : Prop where
  on : On c s L m
  step : Step c s0 s [] m0 m
  keeps : KeepsSlots c m0 m
  same : s.r = s0.r ∧ s.ks = s0.ks ∧ s.es = s0.es ∧ s.rh = s0.rh ∧ s.hk = s0.hk
  words : ∀ w ∈ kWords c s0, WordAt m.dmem (c.slot w.1) w.2.1 w.2.2
  ent : EntSlots c offs f pb m.dmem
  cells : ∀ i < 17, WordAt m.dmem (c.slot (2336 + 4 * i)) 4 (cellOf offs s0.r.fp i)
  inr : ∀ i < 17, cellOf offs s0.r.fp i < maxCells
  out : WordAt m.dmem (c.slot 2080) 8 out
  pb : WordAt m.dmem (c.slot 1296) 8 pb
  mem : s.mem = (readsAll s0.mem ((kcells offs s0.r.fp).take j)).2
  top : ∀ p ∈ (readsAll s0.mem ((kcells offs s0.r.fp).take j)).1, p.1.c2 = 0
  lo : ∀ i p, (readsAll s0.mem ((kcells offs s0.r.fp).take j)).1[i]? = some p →
    WordAt m.dmem (c.slot (144 + 16 * i)) 8 p.1.c0.lane.toNat
  hi : ∀ i p, (readsAll s0.mem ((kcells offs s0.r.fp).take j)).1[i]? = some p →
    WordAt m.dmem (c.slot (152 + 16 * i)) 8 p.1.c1.lane.toNat
  cnts : ∀ i p, (readsAll s0.mem ((kcells offs s0.r.fp).take j)).1[i]? = some p →
    WordAt m.dmem (c.slot (2208 + 4 * i)) 4 p.2
  bound : s.mem.CountsLe ∧ s.mem.counts ≤ 30 * s0.r.steps + j ∧
    s0.r.steps < ProverAsm.Model.Execute.maxSteps
  r15 : reg m .r15 = BitVec.ofNat 64 (4 * j)
  r14 : reg m .r14 = BitVec.ofNat 64 (272 - 16 * j)
  r13 : reg m .r13 = c.ma
  zs : ∀ i, j ≤ i → i < 30 → WordAt m.dmem (c.slot (2208 + 4 * i)) 4 0

omit [Host] in
/-- The first `j` reads' list has `j` entries (`j ≤ 17`). -/
theorem reads_length (x : Mem GPow) (offs : List Nat) (fp : Nat) {j : Nat} (hj : j ≤ 17) :
    (readsAll x ((kcells offs fp).take j)).1.length = j := by
  rw [readsAll_length, List.length_take, kcells_length]
  omega

/-! ## A read's walks' environments -/

/-- **The machine at the store** (3740) matches `sStore`: the cell `a` in RBX, below `used`, R13
the `Mem`; region `5` the page's entry, `6` the cell. -/
theorem store_match {s : LS} {m : MachineData} (h : On c s L m) {a : Nat} (hlt : a < s.mem.used)
    (ha32 : a < 2 ^ 32) (hr : reg m .rbx = BitVec.ofNat 64 a) (h13 : reg m .r13 = c.ma) :
    Match (c.env m (E3.cellEx s.hm a) [5] 0) sStore m := by
  have H := h.held
  have hpg : a < pageCells * s.mem.pages := Nat.lt_of_lt_of_le hlt H.mem.mem.usedLe
  have hpgi : a / pageCells < s.mem.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
  set env := c.env m (E3.cellEx s.hm a) [5] 0 with henv
  have hb5 := E3.cellEx_base5 (c := c) (s := s) m a [5] 0
  have hb6 := E3.cellEx_base6 (c := c) (s := s) m a [5] 0
  have hr' : (Sym.reg .rbx).eval env = BitVec.ofNat 64 a := hr
  have hptr : env.load 2 8 8 = s.hm.pt.ptr :=
    (E3.mem_load (o := 8) H.mem.mem.pages.hdr.2).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hpgp : env.load 5 0 8 = s.hm.pg (a / pageCells) := by
    refine (E1.load_of_wordAt ?_).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    rw [hb5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact H.mem.mem.pages.ptr _ hpgi
  have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
  refine h.handler_match (regs := [(.r13, .ptr 2 0)]) (ws := []) (labs := [])
    (bd := [alignFactAt 0 120 16])
    (al := [(E2.ptAS (.reg .rbx), 5, 0), (E2.cellAS 5 (.reg .rbx), 6, 0)]) (by simp)
    (fun q hq ↦ ?_) (fun p hp ↦ ?_) (by simp) (fun p hp ↦ ?_)
  · simp only [List.mem_singleton] at hq
    subst hq
    exact h.alignAt (by decide) (by decide)
  · simp only [List.mem_singleton] at hp
    subst hp
    exact h13.trans ((eval_ptr (c.env_base_fixed m (E3.cellEx s.hm a) [5] 0 (j := 2) rfl) 0).trans
      (BitVec.add_zero _)).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show (E2.ptAS (.reg .rbx)).eval env = env.base 5 + BitVec.ofInt 64 0
      rw [hb5, hz]
      exact E3.entry_eval hptr (E2.pageS_evalS hr' ha32)
    · show (E2.cellAS 5 (.reg .rbx)).eval env = env.base 6 + BitVec.ofInt 64 0
      rw [hb6, hz]
      exact E3.cell_eval hpgp (E2.low16_evalS hr') (Nat.mod_lt _ (by decide))

/-- The machine at read `j` (3736) matches `sReadAt j`. -/
theorem read_match {s : LS} {m : MachineData} (h : On c s L m) {j : Nat}
    (h15 : reg m .r15 = BitVec.ofNat 64 (4 * j)) (h14 : reg m .r14 = BitVec.ofNat 64 (272 - 16 * j))
    (h13 : reg m .r13 = c.ma) : Match (c.env m [] [] 0) (sReadAt j) m := by
  refine h.handler_match (regs := [(.r15, .lit (4 * j)), (.r14, .lit (272 - 16 * j)), (.r13, .ptr 2 0)])
    (by simp) (by simp) (fun p hp ↦ ?_) (by simp) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact h15
  · exact h14
  · exact h13.trans ((eval_ptr (c.env_base_fixed m [] [] 0 (j := 2) rfl) 0).trans
      (BitVec.add_zero _)).symm

/-- The machine after read `j`'s push (3779) matches `sAfterAt j`. -/
theorem after_match {s : LS} {m : MachineData} (h : On c s L m) {j : Nat}
    (h15 : reg m .r15 = BitVec.ofNat 64 (4 * j)) (h14 : reg m .r14 = BitVec.ofNat 64 (272 - 16 * j))
    (h13 : reg m .r13 = c.ma) : Match (c.env m [] [] 0) (sAfterAt j) m := by
  refine h.handler_match (regs := [(.r15, .lit (4 * j)), (.r14, .lit (272 - 16 * j)), (.r13, .ptr 2 0)])
    (ws := []) (al := []) (labs := []) (bd := [alignFactAt 0 120 16]) (by simp) (fun q hq ↦ ?_)
    (fun p hp ↦ ?_) (by simp) (by simp)
  · simp only [List.mem_singleton] at hq
    subst hq
    exact h.alignAt (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h15
    · exact h14
    · exact h13.trans ((eval_ptr (c.env_base_fixed m [] [] 0 (j := 2) rfl) 0).trans
        (BitVec.add_zero _)).symm

/-! ## One read -/

omit [Host] in
/-- The reads of a list record at most its length. -/
theorem readsFit_all {n s : Nat} : ∀ {x : Mem GPow} (_ : ReadsFit x s n) (l : List Nat), ReadsFit (readsAll x l).2 s (n + l.length)
  | _, h, [] => h
  | _, h, a :: l => by
    have := readsFit_all (h.read a) l
    rwa [Nat.add_assoc, Nat.add_comm 1] at this

/-- **Read `j`** (3736, `j < 17`): the ensure, the store, `grow_one` and the push, the top limb's
test: nonzero, `KeccakInput` and the error exit (`OpPost`'s error branch); else on to
`readNext j` at read `j + 1`'s state. -/
theorem read_step (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (hgo : ReadsGrowOneSpec c.rt c.S) (hS : ExecErrorNewAllocSpec c.rt c.S) (hbaby : BabyBlocksPos)
    {mo : Vector Nat 4} {tail b8 cap out : Nat} {xs : Vector Nat 2} {fl : KeccakFlags} {pb : Nat}
    {s0 : LS} {m0 : MachineData} (h0 : On c s0 L m0) (hrf : ReadsFit s0.mem s0.r.steps 0) {j : Nat} (hj : j < 17) {s : LS}
    {st : MachineState}
    (hL : ReadLoop c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out j s st.data)
    (hpc : st.pc = Host.addrOf (k + 3736)) {R : MachineState → Prop}
    (herr : ∀ st', OpPost c k s0 L (.keccak mo tail b8 cap out xs fl) m0 st' →
      FailStop (OpFails c s0 (.keccak mo tail b8 cap out xs fl) ∧ c.Wide) st' ∨ ReadsFail s0.mem (keccakOffsets mo tail b8 cap out xs) s0.r.fp → R st')
    (hnext : ∀ (st' : MachineState) (s' : LS), st'.pc = Host.addrOf (k + readNext j) →
      ReadLoop c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out (j + 1) s' st'.data →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  set offs := keccakOffsets mo tail b8 cap out xs with hoffs
  set a := cellOf offs s0.r.fp j with ha
  have hon := hL.on
  have hnw := hon.frame_noWrap
  have hF : frameBytes = 2696 := rfl
  have hstop : ∀ st', FailStop (OpFails c s0 (.keccak mo tail b8 cap out xs fl) ∧ c.Wide) st' → Eventually (step1 Host.exe) R st' := fun st' h ↦
    .done _ (herr st' (.inr h) (.inl h))
  have ha32 : a < 2 ^ 32 := by have := hL.inr j hj; unfold maxCells at this; omega
  have hms : ProverAsm.Model.Execute.maxSteps = 134217728 := by decide
  have hcnt : (s.mem.cells a).count + 1 < 2 ^ 32 := by
    have h1 := hL.bound.1 a
    have h2 := hL.bound.2.1
    have h3 := hL.bound.2.2
    omega
  have hlen : j < (kcells offs s0.r.fp).length := by rw [kcells_length]; exact hj
  have hka : (kcells offs s0.r.fp)[j] = a := kcells_get offs s0.r.fp hlen
  have hrl := reads_length s0.mem offs s0.r.fp (Nat.le_of_lt hj)
  -- The cell, as the ensure loads it.
  have haS : (cellS j).eval (c.env st.data [] [] 0) = BitVec.ofNat 64 a := by
    have := slot_load (c := c) (m := st.data) (ex := []) (ro := []) (ret := 0) (hL.cells j hj)
    rwa [show 2336 + 4 * j + 8 = 2344 + 4 * j by omega] at this
  obtain ⟨Sl, hw0, hens⟩ := ens_walk hj
  simp only [ensLeaf, Bool.and_eq_true, decide_eq_true_eq] at hens
  obtain ⟨⟨⟨⟨⟨hlm, hlsp⟩, hlbx⟩, hl13⟩, hl14⟩, hl15⟩ := hens
  obtain ⟨⟨hgw, hgf, hgsp, hgdi, hgsi, hg13, hgk⟩, hrm, hrsp, hrk⟩ := grow_leaves
  have hm0 := read_match hon hL.r15 hL.r14 hL.r13
  rw [show st = ⟨st.data, Host.addrOf (k + 3736)⟩ from by rw [← hpc]]
  refine hon.ensure_stepG hpl hg ha32 haS (r := .rbx) (by decide) (rs := [.r13, .r14, .r15])
    (by decide) (rpm := [.r13]) (fun x hx ↦ by simp at hx; subst hx; exact hL.r13) (by simp)
    hw0 hm0 rG rGr
    ⟨hlm, hlsp, hlbx, fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact .inr ⟨_, hl13, rfl⟩
      · exact .inr ⟨_, hl14, rfl⟩
      · exact .inr ⟨_, hl15, rfl⟩⟩
    ⟨hgw, hgf, hgsp, hgdi, hgsi, fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact .inl (hgk _ (by simp))
      · exact .inr ⟨by simp, hg13⟩
      · exact .inl (hgk _ (by simp))
      · exact .inl (hgk _ (by simp))⟩
    ⟨hrm, hrsp, hrk⟩ hstop
    fun st1 hpc1 σ' hmh tb' hon1 hst1 hlt hr1 hrs1 hfr1 ↦ ?_
  -- The store, from the covered cell.
  set s1 : LS := { s with σ := σ', mem := s.mem.ensure a, hm := hmh, tb := tb' } with hs1
  have H1 := hon1.held
  have hpg : a < pageCells * s1.mem.pages := Nat.lt_of_lt_of_le hlt H1.mem.mem.usedLe
  have hcnt1 : (s1.mem.cells a).count + 1 < 2 ^ 32 := by
    show ((s.mem.ensure a).cells a).count + 1 < 2 ^ 32
    rw [ensure_cells]; exact hcnt
  have hsz1 : s1.mem.unwrittenReads.size < 2 ^ 59 := by
    show (s.mem.ensure a).unwrittenReads.size < 2 ^ 59
    rw [ProverAsm.Model.Execute.Mem.reads_ensure, hL.mem]
    exact (readsFit_all hrf _).lt (by rw [List.length_take]; omega)
  have h13' : reg st1.data .r13 = c.ma := (hrs1 .r13 (by simp)).trans hL.r13
  have hmS := store_match hon1 hlt ha32 hr1 h13'
  have hpage : readPage.eval (c.env st1.data (E3.cellEx s1.hm a) [5] 0) = false := by
    have hlen' : (c.env st1.data (E3.cellEx s1.hm a) [5] 0).load 2 16 8 =
        BitVec.ofNat 64 s1.mem.pages := E3.mem_load (o := 16) H1.mem.mem.pages.len
    have hp64 : s1.mem.pages < 2 ^ 64 := by
      have := E1.wordAt_lt H1.mem.mem.pages.len; simpa using this
    show (!(pageLt .rbx).eval _) = false
    rw [pageLt_eval hr1 ha32 hlen' hp64]
    have : a / pageCells < s1.mem.pages := by
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
    simpa using this
  have hloads : CellLoads (c.env st1.data (E3.cellEx s1.hm a) [5] 0) (s.mem.cells a) := by
    have := hon1.cellLoads hpg [5] 0
    rwa [show s1.mem.cells a = s.mem.cells a from congrFun (ensure_cells s.mem a) a] at this
  obtain ⟨l0, l8, l16, l24⟩ := hloads
  obtain ⟨⟨lv, hwS, hlvS, hfac⟩, hO, hP⟩ := store_ok
  refine hon1.read_stepG hpl hgo hbaby hlt ha32 hcnt1 hsz1 hmS hwS hlvS hpage
    (fun h hu ↦ E3.Set.cntS_eval h hu)
    (fun lf hlf hst {_} {_} {_} hc h hu hv hv32 ↦ tmK_eval (hfac lf hlf hst).2 hc h hu hv hv32)
    rO hO rP hP
    (fun S m1 m' ex ret hl hmS1 _ hk _ ↦ by
      obtain ⟨lf, hlf, rfl, hst⟩ := hl
      have hf := storeFacts_spec (hfac lf hlf hst).1
      exact E3.Jump.trunc_eval ((hk .rbx (by simp [readKeep])).trans
        ((reg_kept hmS1 hf.1).trans hr1)) ha32)
    hpc1 rfl hstop
    fun st' s' m1 S hpc' hmem hr hks hes hrh hhk hon' hstep hkeep hlS hmS1 hkr hrm' hrv hfa hfrL ↦ ?_
  obtain ⟨lf, hlf, rfl, hst⟩ := hlS
  obtain ⟨fbx, f14, f15, f12, fdi, flo, fhi⟩ := storeFacts_spec (hfac lf hlf hst).1
  set w := s.mem.cells a with hw
  -- The registers at 3779.
  have r12' : reg st'.data .r12 = BitVec.ofNat 64 w.count :=
    (hkr .r12 (by simp [readKeep])).trans ((hmS1.regs .r12 _ f12).trans l24)
  have rdi' : reg st'.data .rdi = BitVec.ofNat 64 w.word.c2.lane.toNat :=
    (hrv (.rdi, 128) (by simp)).trans ((hmS1.regs .rdi _ fdi).trans l16)
  have r15' : reg st'.data .r15 = BitVec.ofNat 64 (4 * j) :=
    (hkr .r15 (by simp [readKeep])).trans ((reg_kept hmS1 f15).trans
      ((hrs1 .r15 (by simp)).trans hL.r15))
  have r14' : reg st'.data .r14 = BitVec.ofNat 64 (272 - 16 * j) :=
    (hkr .r14 (by simp [readKeep])).trans ((reg_kept hmS1 f14).trans
      ((hrs1 .r14 (by simp)).trans hL.r14))
  have r13' : reg st'.data .r13 = c.ma := hrm' .r13 (by simp)
  -- The low limbs the store spilled.
  have v112 := E3.Jump.spill_through hmS1 (o := 112) (by decide) flo hnw hfa l0
    w.word.c0.lane.toNat_lt
  have v120 := E3.Jump.spill_through hmS1 (o := 120) (by decide) fhi hnw hfa l8
    w.word.c1.lane.toNat_lt
  -- The frame through the read, off its spills.
  have hb0 : (c.env st1.data (E3.cellEx s1.hm a) [5] 0).regions[0]? =
      some (c.R - 8#64, frameBytes) := rfl
  have thr : ∀ {o n v : Nat}, o + 8 + n ≤ 2696 → 0 < n → (o + 8 + n ≤ 120 ∨ 144 ≤ o + 8) →
      WordAt st.data.dmem (c.slot o) n v → WordAt st'.data.dmem (c.slot o) n v :=
    fun hle hn hd hW ↦ E3.Jump.word_through hb0 hnw (lim := readLim) (by rw [hF]; exact hle) hn
      (by simp [readLim]; omega) hW hfr1 hfrL hfa
  have ks1 : KeepsSlots c m0 st'.data := fun p hp ↦
    (hkeep p hp).trans ((hfr1 p (E3.local_above (hl := false) hnw (.inl hp))).trans (hL.keeps p hp))
  have hst1' : Step c s0 s' [] m0 st'.data :=
    Step.trans h0 hon hL.step (Step.trans hon hon1 hst1 hstep)
  -- The top limb's test (3779).
  have hwfA : (c.env st'.data [] [] 0).WFRo := hon'.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj' _ ↦ by simp at hj'
  have hmA := after_match hon' r15' r14' r13'
  have hte0 : topC.eval (c.env st'.data [] [] 0) = decide (w.word.c2 ≠ 0) := topC_eval rdi'
  have hRB := readsAll_take_succ s0.mem (kcells offs s0.r.fp) hlen
  rw [hka, ← hL.mem] at hRB
  obtain ⟨SA0, SA1, hwA, hteL, halL⟩ := after_walk hj
  refine walk_then hpl hwA hwfA ⟨trivial, trivial, trivial⟩ hpc' hmA
    ⟨fun st2 ⟨hm2, hc, hpc2⟩ ↦ ?_, fun st2 ⟨hm2, hc, hpc2⟩ ↦ ?_, trivial⟩
  · -- The top limb nonzero: `KeccakInput`.
    have htop : w.word.c2 ≠ 0 := of_decide_eq_true (hte0.symm.trans hc.1)
    simp only [topErrLeaf, Bool.and_eq_true, decide_eq_true_eq] at hteL
    obtain ⟨hw2, hrsp2⟩ := hteL
    obtain ⟨hon2, hkl2, hst2⟩ := hon'.leaf hwfA hm2 hrsp2 hw2 (hl := false) (by decide)
    obtain ⟨hk1, lvE, hwE, hlvE⟩ := keccakInput_leaves
    have hprog : WordAt st2.data.dmem (c.slot 40) 8 c.ph.program.toNat :=
      hon2.slots.1 (40, 8, c.ph.program.toNat)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hok : ∀ i < 17, E5.keccakCellAt offs s0.r.fp i = .ok (cellOf offs s0.r.fp i) := fun i hi ↦
      keccakCellAt_ok (cellParts_eq offs i) (hL.inr i hi)
    have hfail : ProverAsm.Model.Execute.keccakReads s0.mem (kcells offs s0.r.fp) = .error .keccakInput := by
      refine keccakReads_err s0.mem (kcells offs s0.r.fp) hlen hL.top ?_
      rw [hka, ← hL.mem, read_word]
      exact htop
    have hrun : ProverAsm.Model.Execute.runOp c.plan s0.ks s0.mem s0.r
        (.keccak mo tail b8 cap out xs fl) = .error .keccakInput :=
      runOp_keccak_reads_error _ _ _ _ mo tail b8 cap out xs fl (cellOf offs s0.r.fp) hok hfail
    refine (fault_exitG hpl hS hbaby (oo := 464) (of := 752) (by decide) (by decide)
      (by decide) (.inl (by decide)) rKe hk1 hon2 hpc2 (prog_load (op := 40) hprog) (fun _ ↦ rfl)
      (by decide) (by decide) (fun _ _ h ↦ absurd h List.not_mem_nil) hwE hlvE
      fun _ hm ↦ hon2.pcIs_dx hm rKe_dx).mono ?_
    rintro st3 (⟨hpc3, hkl3, s3, eb, hon3, hstep3, herrAt, hfresh, -, -⟩ | hstop3)
    · exact herr st3 (.inl ⟨fun p hp ↦ (hkl3 p (.inl hp)).trans ((hkl2 p (.inl hp)).trans (ks1 p hp)),
        .inr (.inr ⟨hpc3, s3, eb, .keccakInput, hon3,
          Step.trans h0 hon' hst1' (Step.trans hon' hon2 hst2 hstep3), herrAt, hfresh, hrun⟩)⟩) (.inr (.inr hfail))
    · exact herr st3 (.inr (hstop3.with ⟨_, hrun⟩)) (.inl (hstop3.with ⟨_, hrun⟩))
  · -- The top limb zero: the low limbs and the count to the frame, on.
    have htop0 : w.word.c2 = 0 := by
      have := hte0.symm.trans hc.1
      simpa using this
    simp only [afterLeaf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at halL
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hww, hff⟩, hlo⟩, hhi⟩, hcn⟩, hrsp2⟩, h13⟩, h14⟩, h15⟩ := halL
    obtain ⟨hon2, hkl2, hst2⟩ := hon'.leaf hwfA hm2 hrsp2 hww (hl := false) hff
    have keep : ∀ {o n v : Nat}, o + 8 + n ≤ 2696 → 0 < n → (o + 8 + n ≤ 120 ∨ 144 ≤ o + 8) →
        (o + 8 + n ≤ 152 + 16 * j ∨ 168 + 16 * j ≤ o + 8) →
        (o + 8 + n ≤ 2216 + 4 * j ∨ 2220 + 4 * j ≤ o + 8) →
        WordAt st.data.dmem (c.slot o) n v → WordAt st2.data.dmem (c.slot o) n v :=
      fun hle hn h1 h2 h3 hW ↦ hon'.slot_kept hwfA hm2 hww (by simp) (by rw [hF]; exact hle) hn
        (by simp; omega) (thr hle hn h1 hW)
    have hbA : (c.env st'.data [] [] 0).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
    have e0 : (Sym.load 0 120 8).eval (c.env st'.data [] [] 0) =
        BitVec.ofNat 64 w.word.c0.lane.toNat := slot_load (o := 112) v112
    have e1 : (Sym.load 0 128 8).eval (c.env st'.data [] [] 0) =
        BitVec.ofNat 64 w.word.c1.lane.toNat := slot_load (o := 120) v120
    have hc32 : w.count < 2 ^ 32 := by omega
    have e2 : (Sym.un .trunc .W32 (.reg .r12)).eval (c.env st'.data [] [] 0) =
        BitVec.ofNat 64 w.count := E3.Jump.trunc_eval r12' hc32
    have nlo : WordAt st2.data.dmem (c.slot (144 + 16 * j)) 8 w.word.c0.lane.toNat := by
      have := wordAt_of_write hm2 hbA (o := 152 + 16 * j) (n := 8) (by rw [hF]; omega) hlo
        (by rw [e0, E1.toNat_ofNat_lt w.word.c0.lane.toNat_lt]; have := w.word.c0.lane.toNat_lt; omega)
      rwa [e0, E1.toNat_ofNat_lt w.word.c0.lane.toNat_lt,
        show 152 + 16 * j = 144 + 16 * j + 8 by omega, slot_eq0] at this
    have nhi : WordAt st2.data.dmem (c.slot (152 + 16 * j)) 8 w.word.c1.lane.toNat := by
      have := wordAt_of_write hm2 hbA (o := 160 + 16 * j) (n := 8) (by rw [hF]; omega) hhi
        (by rw [e1, E1.toNat_ofNat_lt w.word.c1.lane.toNat_lt]; have := w.word.c1.lane.toNat_lt; omega)
      rwa [e1, E1.toNat_ofNat_lt w.word.c1.lane.toNat_lt,
        show 160 + 16 * j = 152 + 16 * j + 8 by omega, slot_eq0] at this
    have ncn : WordAt st2.data.dmem (c.slot (2208 + 4 * j)) 4 w.count := by
      have := wordAt_of_write hm2 hbA (o := 2216 + 4 * j) (n := 4) (by rw [hF]; omega) hcn
        (by rw [e2, E1.toNat_ofNat_lt (by omega)]; omega)
      rwa [e2, E1.toNat_ofNat_lt (by omega),
        show 2216 + 4 * j = 2208 + 4 * j + 8 by omega, slot_eq0] at this
    have hmem' : s'.mem = (s.mem.read a).2.2 :=
      hmem.trans (congrArg (fun x ↦ x.2.2) (read_ensure hlt))
    have hent := hL.ent
    refine hnext st2 s' hpc2 ⟨hon2, Step.trans h0 hon' hst1' hst2,
      fun p hp ↦ (hkl2 p (.inl hp)).trans (ks1 p hp),
      ⟨hr.trans hL.same.1, hks.trans hL.same.2.1, hes.trans hL.same.2.2.1,
        hrh.trans hL.same.2.2.2.1, hhk.trans hL.same.2.2.2.2⟩,
      fun w' hw' ↦ by
        obtain ⟨h1, h2, h3⟩ := kWords_lay c s0 w' hw'
        exact keep (by omega) h2 (by omega) (by omega) (by omega) (hL.words w' hw'),
      ⟨fun i hi ↦ keep (by omega) (by omega) (by omega) (by omega) (by omega) (hent.offs i hi),
        keep (by omega) (by omega) (by omega) (by omega) (by omega) hent.flags,
        keep (by omega) (by omega) (by omega) (by omega) (by omega) hent.w1344,
        keep (by omega) (by omega) (by omega) (by omega) (by omega) hent.w1348⟩,
      fun i hi ↦ keep (by omega) (by omega) (by omega) (by omega) (by omega) (hL.cells i hi),
      hL.inr, keep (by omega) (by omega) (by omega) (by omega) (by omega) hL.out,
      keep (by omega) (by omega) (by omega) (by omega) (by omega) hL.pb,
      by rw [hRB, hmem'], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun i hji hi ↦ keep (by omega) (by omega) (by omega) (by omega) (by omega) (hL.zs i (by omega) hi)⟩
    · rw [hRB]
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hL.top p hp
      · simp only [List.mem_singleton] at hp
        subst hp
        rw [read_word]
        exact htop0
    · rw [hRB]
      intro i p hp
      rcases getElem?_snoc hp with hp | ⟨rfl, rfl⟩
      · have hi : i < j := by rw [← hrl]; exact (List.getElem?_eq_some_iff.mp hp).1
        exact keep (by omega) (by omega) (by omega) (by omega) (by omega) (hL.lo i p hp)
      · rw [hrl, read_word]
        exact nlo
    · rw [hRB]
      intro i p hp
      rcases getElem?_snoc hp with hp | ⟨rfl, rfl⟩
      · have hi : i < j := by rw [← hrl]; exact (List.getElem?_eq_some_iff.mp hp).1
        exact keep (by omega) (by omega) (by omega) (by omega) (by omega) (hL.hi i p hp)
      · rw [hrl, read_word]
        exact nhi
    · rw [hRB]
      intro i p hp
      rcases getElem?_snoc hp with hp | ⟨rfl, rfl⟩
      · have hi : i < j := by rw [← hrl]; exact (List.getElem?_eq_some_iff.mp hp).1
        exact keep (by omega) (by omega) (by omega) (by omega) (by omega) (hL.cnts i p hp)
      · rw [hrl, read_count]
        exact ncn
    · rw [hmem']
      have h1 := E3.Xor.counts_le_read hL.bound.1 a
      have h2 := hL.bound.2.1
      exact ⟨hL.bound.1.read a, by omega, hL.bound.2.2⟩
    · show st2.data.regs.get64 .r15 = _
      rw [hm2.regs .r15 _ h15]
      show BitVec.ofNat 64 (4 * j + 4) = _
      exact congrArg (BitVec.ofNat 64) (by omega)
    · show st2.data.regs.get64 .r14 = _
      rw [hm2.regs .r14 _ h14]
      show BitVec.ofNat 64 (256 - 16 * j) = _
      exact congrArg (BitVec.ofNat 64) (by omega)
    · exact reg_ma hm2 h13

/-! ## The 17 reads -/

/-- **The reads from read `j`** (3736): each on (`read_step`), to `keccak_input`'s call (4151) at
`ReadLoop … 17`; or `OpPost`'s error branch, or a stop. -/
theorem reads_from (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (hgo : ReadsGrowOneSpec c.rt c.S) (hS : ExecErrorNewAllocSpec c.rt c.S) (hbaby : BabyBlocksPos)
    {mo : Vector Nat 4} {tail b8 cap out : Nat} {xs : Vector Nat 2} {fl : KeccakFlags} {pb : Nat}
    {s0 : LS} {m0 : MachineData} (h0 : On c s0 L m0) (hrf : ReadsFit s0.mem s0.r.steps 0) {R : MachineState → Prop}
    (herr : ∀ st', OpPost c k s0 L (.keccak mo tail b8 cap out xs fl) m0 st' →
      FailStop (OpFails c s0 (.keccak mo tail b8 cap out xs fl) ∧ c.Wide) st' ∨ ReadsFail s0.mem (keccakOffsets mo tail b8 cap out xs) s0.r.fp → R st')
    (hdone : ∀ (st : MachineState) (s : LS), st.pc = Host.addrOf (k + 4151) →
      ReadLoop c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out 17 s st.data →
      Eventually (step1 Host.exe) R st) :
    ∀ n j, j + n + 1 = 17 → ∀ (s : LS) (st : MachineState), st.pc = Host.addrOf (k + 3736) →
      ReadLoop c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out j s st.data →
      Eventually (step1 Host.exe) R st
  | 0, j, hj, s, st, hpc, hL => by
    refine read_step hpl hg hgo hS hbaby h0 hrf (by omega) hL hpc herr fun st' s' hpc' hL' ↦ ?_
    have hj16 : j = 16 := by omega
    subst hj16
    exact hdone st' s' hpc' hL'
  | n + 1, j, hj, s, st, hpc, hL => by
    refine read_step hpl hg hgo hS hbaby h0 hrf (by omega) hL hpc herr fun st' s' hpc' hL' ↦ ?_
    have hn : readNext j = 3736 := by simp [readNext, show j ≠ 16 by omega]
    exact reads_from hpl hg hgo hS hbaby h0 hrf herr hdone n (j + 1) (by omega) s' st'
      (hpc'.trans (by rw [hn])) hL'

/-- **The cells done, the reads' start** (3736): `CellsDone` is `ReadLoop … 0`. -/
theorem reads_start {s : LS} {m0 m : MachineData} {offs : List Nat} {fl : KeccakFlags}
    {pb out : Nat} (hD : CellsDone c s L m0 offs fl pb out m)
    (hcnt : s.mem.CountsLe ∧ s.mem.counts ≤ 30 * s.r.steps ∧
      s.r.steps < ProverAsm.Model.Execute.maxSteps) :
    ReadLoop c s L m0 offs fl pb out 0 s m := by
  have hit := hD.run.iter
  refine ⟨hD.run.on, hD.run.step, hD.run.keeps, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun w hw ↦ ?_, hD.ent,
    hD.cells, hD.inr, hD.out, hD.pb, rfl, fun p hp ↦ by simp [readsAll] at hp,
    fun i p hp ↦ by simp [readsAll] at hp, fun i p hp ↦ by simp [readsAll] at hp,
    fun i p hp ↦ by simp [readsAll] at hp, ⟨hcnt.1, hcnt.2.1, hcnt.2.2⟩,
    by rw [hD.r15]; rfl, hD.r14, hD.r13, fun i _ hi ↦ hD.zs i hi⟩
  simp only [kWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hit.1
  · exact hit.2.1
  · exact hit.2.2.1
  · exact hit.2.2.2.1
  · exact hit.2.2.2.2.1
  · exact hit.2.2.2.2.2.1
  · exact hD.run.count

/-- **The entry, the 17 cells and the 17 reads** (3497 to 4151): from `OpPre`, `ReadLoop … 17` at
`keccak_input`'s call with the placed byte some `pb` (`PlaceByte`); or `OpPost`'s error branch
(a cell past `MAX_CELLS`, a word read with a top limb), or a stop. -/
theorem reads_ok (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (hgo : ReadsGrowOneSpec c.rt c.S) (hS : ExecErrorNewAllocSpec c.rt c.S) (hbaby : BabyBlocksPos)
    {mo : Vector Nat 4} {tail b8 cap out : Nat} {xs : Vector Nat 2} {fl : KeccakFlags}
    {s : LS} {m : MachineData} (h : OpPre c s L (.keccak mo tail b8 cap out xs fl) m)
    {R : MachineState → Prop}
    (herr : ∀ st', OpPost c k s L (.keccak mo tail b8 cap out xs fl) m st' →
      FailStop (OpFails c s (.keccak mo tail b8 cap out xs fl) ∧ c.Wide) st' ∨ ReadsFail s.mem (keccakOffsets mo tail b8 cap out xs) s.r.fp → R st')
    (hdone : ∀ (st : MachineState) (s' : LS) (pb : Nat), st.pc = Host.addrOf (k + 4151) →
      PlaceByte fl pb →
      ReadLoop c s L m (keccakOffsets mo tail b8 cap out xs) fl pb out 17 s' st.data →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + 3497)⟩ :=
  cells_ok hpl hS hbaby h herr fun st pb hpc hpb hD ↦
    reads_from hpl hg hgo hS hbaby h.on h.readsFit herr (fun st' s' hpc' hL ↦ hdone st' s' pb hpc' hpb hL)
      16 0 rfl s st hpc (reads_start hD ⟨h.cnt.1, h.cnt.2.1, h.cnt.2.2.2⟩)

/-- The reads' counts: each read's count before it (`readsAll`), in the cells' order. -/
def rcOf (x : Mem GPow) (offs : List Nat) (fp : Nat) : List Nat :=
  (readsAll x (kcells offs fp)).1.map (·.2)

omit [Host] in
theorem rcOf_length (x : Mem GPow) (offs : List Nat) (fp : Nat) : (rcOf x offs fp).length = 17 := by
  simp [rcOf, readsAll_length, kcells_length]

/-- **The row's counts' slots after the reads**: at read `17`, the reads' counts (`rcOf`) at
`2208 + 4 i`, the other thirteen zero. -/
theorem ReadLoop.cn {s0 : LS} {m0 : MachineData} {offs : List Nat} {f : KeccakFlags}
    {pb out : Nat} {s : LS} {m : MachineData} (hL : ReadLoop c s0 L m0 offs f pb out 17 s m) :
    ∀ i < 30, WordAt m.dmem (c.slot (2208 + 4 * i)) 4 ((rcOf s0.mem offs s0.r.fp).getD i 0) := by
  intro i hi
  have ht : (kcells offs s0.r.fp).take 17 = kcells offs s0.r.fp :=
    List.take_of_length_le (by rw [kcells_length])
  by_cases h17 : i < 17
  · have hl : i < (readsAll s0.mem (kcells offs s0.r.fp)).1.length := by
      rw [readsAll_length, kcells_length]; exact h17
    have hp := hL.cnts i _ (by rw [ht]; exact List.getElem?_eq_getElem hl)
    simpa [rcOf, List.getD_eq_getElem?_getD, List.getElem?_map, hl] using hp
  · rw [getD_of_length_le _ (by rw [rcOf_length]; omega)]
    exact hL.zs i (by omega) hi

end

#guard_axioms reads_ok

/-! ## The row's counts in the model -/

public section

/-- **A `KECCAK` step's cells**: its 17 reads (`kcells`), then its `written` cells from `fp + out`. -/
theorem emit_keccak_cells {prog : LeanVM.Semantics.LeanIsaProgram} {x : Mem GPow}
    {r : ProverAsm.Model.Execute.Run} {mo : Vector Nat 4} {tail b8 cap out : Nat}
    {xs : Vector Nat 2} {fl : KeccakFlags} :
    (ProverAsm.Model.Execute.emitOf prog x r (.keccak mo tail b8 cap out xs fl)).cells =
      kcells (keccakOffsets mo tail b8 cap out xs) r.fp ++
        (List.range fl.written).map (r.fp + out + ·) := by
  simp only [ProverAsm.Model.Execute.emitOf, kcells]
  congr 1

/-- **A `KECCAK` row's counts** from the cells' counts `x.cnt` before it: the reads' (`rcOf`), then
the written cells', from the counts after the reads. -/
theorem keccak_rowCounts {prog : LeanVM.Semantics.LeanIsaProgram} {x : Mem GPow}
    {r : ProverAsm.Model.Execute.Run} {mo : Vector Nat 4} {tail b8 cap out : Nat}
    {xs : Vector Nat 2} {fl : KeccakFlags}
    (h30 : countsOf (ProverAsm.Model.Execute.emitOf prog x r (.keccak mo tail b8 cap out xs fl)).ins
      = 30) {i : Nat} (hi : i < 30) :
    (rowCounts (ProverAsm.Model.Execute.emitOf prog x r (.keccak mo tail b8 cap out xs fl))
      x.cnt).getD i 0 =
      (rcOf x (keccakOffsets mo tail b8 cap out xs) r.fp ++
        readCountsN ((List.range fl.written).map (r.fp + out + ·))
          (readsAll x (kcells (keccakOffsets mo tail b8 cap out xs) r.fp)).2.cnt).getD i 0 := by
  unfold rowCounts
  rw [h30, getD_range_map _ hi, emit_keccak_cells, readCountsN_append, rcOf,
    (readsAll_counts x _).1, (readsAll_counts x _).2]

end

end ProverX64V3Clmul.Execute.WalkMem.E5.Pre
