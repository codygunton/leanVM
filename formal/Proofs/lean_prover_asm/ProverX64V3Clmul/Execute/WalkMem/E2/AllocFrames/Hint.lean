module

public import ProverX64V3Clmul.Execute.WalkMem.E2.AllocFrames.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Kit
public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E2.GetWord
public import ProverX64V3Clmul.Execute.WalkMem.E2.HintStep
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.DlogStep
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Model
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.PowRun
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Look
public import ProverX64V3Clmul.Execute.HeapBaseMiss
public import ProverAsm.FieldE.F64
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `AllocFrames` handler (x86-64): `HintOk`

`hintOk_allocFrames`: `RHint::AllocFrames { ptr, size, end, start_inverse, tail }` (tag `1`) enters
at `.LBB484_28` (270), the shared dispatch (`disp_step`) to `.LBB484_29` (278), then
(`AllocFrames.Walks`):

- `entry_step`: the cell `fp + end`, R14 `tail`, RBX `start_inverse` (`AtGet`); past `MAX_CELLS`,
  `OutOfMemory` (`oom_step`);
- `Mem::get` (`get_wordG`, R14 not the hint, at the machine past the entry);
- `log_step`: `in_k` (`NotInK`), the product `span` (`Field.Inv.eval_mulT`, `NotAGPower` if `0`),
  then `g_log_below(span, MAX_CELLS)`: the index's probe (`probeP`) or `GPow::log_miss`
  (`PutSt.logMiss`); none is `NotAGPower`, else `AtOvf` at 1628;
- `ovf_step`: `size · n + tail` past 32 bits `OutOfMemory`, else the allocation (`alloc_step`).

Every fault leaves through `fault_exitG` (`PutSt.faultG`). The model:
`runHint_allocFrames_*`, one per outcome.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.AllocFrames

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec WordE)
open ProverX64V3Clmul.Execute.WalkMem.E2.Alloc (AtDisp AllocAt disp_step alloc_step)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (sNone)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp (notKC notKC_eval)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (idxOf boundC_false homeR_eval shR_eval
  small2C_eval none2C_eval gLogBelow_found gLogBelow_miss gLogOr_some gLogOr_none lookupEx)
open ProverX64V3Clmul.Hints.FindProof (kOf kOf_eq)
open ProverX64V3Clmul.Execute.HeapBase (logMiss_lt)
open ProverAsm.Model.Execute (RHint Mem Run Fault GPowTable maxCells runHint allocate inK)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)

/-! ## The model -/

section
variable {T : Type} [GPowTable T] (m : Mem T) (r : Run) {ptr size stop tail : Nat} {si : K}
  (sid : Nat) {x : K}

/-- **`AllocFrames`, the end's cell past `MAX_CELLS`**: `OutOfMemory`. -/
public theorem runHint_allocFrames_oom (h : ¬ r.fp + stop < maxCells) :
    runHint m r (.allocFrames ptr size stop si tail) sid = .error .outOfMemory := by
  simp only [runHint, E2.cellAt_eq, h, ↓reduceIte, E2.errB]

/-- **`AllocFrames`, the end's word not in `K`**: `in_k`'s fault. -/
public theorem runHint_allocFrames_inK (h : r.fp + stop < maxCells) {f : Fault}
    (hk : inK (m.word (r.fp + stop)) = .error f) :
    runHint m r (.allocFrames ptr size stop si tail) sid = .error f := by
  simp only [runHint, E2.cellAt_eq, h, ↓reduceIte, E2.okB, hk, E2.errB]

/-- **`AllocFrames`, `span = 0`**: `NotAGPower`. -/
public theorem runHint_allocFrames_zero (h : r.fp + stop < maxCells)
    (hk : inK (m.word (r.fp + stop)) = .ok x) (hz : x * si = 0) :
    runHint m r (.allocFrames ptr size stop si tail) sid = .error (.notAGPower 0) := by
  simp only [runHint, E2.cellAt_eq, h, ↓reduceIte, E2.okB, hk, hz, E2.throwE]; rfl

/-- **`AllocFrames`, no logarithm of `span` below `MAX_CELLS`**: `NotAGPower`. -/
public theorem runHint_allocFrames_log (h : r.fp + stop < maxCells)
    (hk : inK (m.word (r.fp + stop)) = .ok x) (hz : x * si ≠ 0)
    (hl : m.gLogOr (x * si) maxCells (.notAGPower (x * si)) = .error (.notAGPower (x * si))) :
    runHint m r (.allocFrames ptr size stop si tail) sid = .error (.notAGPower (x * si)) := by
  simp only [runHint, E2.cellAt_eq, h, ↓reduceIte, E2.okB, hk, hz, hl, E2.errB]

/-- **`AllocFrames`, the logarithm `e`, `size · e + tail` past 32 bits**: `OutOfMemory`. -/
public theorem runHint_allocFrames_ovf (h : r.fp + stop < maxCells)
    (hk : inK (m.word (r.fp + stop)) = .ok x) (hz : x * si ≠ 0) {e : Nat} {m' : Mem T}
    (hl : m.gLogOr (x * si) maxCells (.notAGPower (x * si)) = .ok (e, m'))
    (hov : ¬ (size * e < 2 ^ 32 ∧ size * e + tail < 2 ^ 32)) :
    runHint m r (.allocFrames ptr size stop si tail) sid = .error .outOfMemory := by
  simp only [runHint, E2.cellAt_eq, h, ↓reduceIte, E2.okB, hk, hz, hl, hov,
    E2.throwE]

/-- **`AllocFrames`, the logarithm `e`**: the allocation of `size · e + tail` cells. -/
public theorem runHint_allocFrames_ok (h : r.fp + stop < maxCells)
    (hk : inK (m.word (r.fp + stop)) = .ok x) (hz : x * si ≠ 0) {e : Nat} {m' : Mem T}
    (hl : m.gLogOr (x * si) maxCells (.notAGPower (x * si)) = .ok (e, m'))
    (hok : size * e < 2 ^ 32 ∧ size * e + tail < 2 ^ 32) :
    runHint m r (.allocFrames ptr size stop si tail) sid = allocate m' r ptr (size * e + tail) := by
  simp only [runHint, E2.cellAt_eq, h, ↓reduceIte, E2.okB, hk, hz, hl, hok,
    and_self]

end

/-! ## The symbolic values -/

section
variable [Kraken.Labels] {env : Env}

/-- The cell `fp + end` and its test. -/
theorem cellF_eval {fp stop : Nat} (h56 : env.load 0 56 8 = BitVec.ofNat 64 fp)
    (h12 : env.load 5 12 4 = BitVec.ofNat 64 stop) (hf : fp < 2 ^ 32) (hs : stop < 2 ^ 32) :
    cellFC.eval env = decide (fp + stop < maxCells) ∧
      cellFS.eval env = BitVec.ofNat 64 (fp + stop) := by
  have hv : cellFS.eval env = BitVec.ofNat 64 (fp + stop) := by
    show BinOp.apply .add .W64 (env.load 0 56 8) (env.load 5 12 4) = _
    rw [h56, h12]
    apply BitVec.eq_of_toNat_eq
    simp [BinOp.apply, low, ext, Width.bits]
  refine ⟨?_, hv⟩
  show CmpOp.apply .ult .W64 (cellFS.eval env) (BitVec.ofNat 64 268435456) = _
  rw [hv]
  have hN : (BitVec.ofNat 64 (fp + stop)).toNat = fp + stop := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [CmpOp.apply, low_W64, BitVec.ult, hN, BitVec.toNat_ofNat, maxCells]
  rfl

/-- `testq %rbx, %rbx`: a value `0`. -/
theorem zeroC_eval (x : Sym) :
    (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env = decide (x.eval env = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (x.eval env) (x.eval env))
    (BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.and_self]
  exact Bool.eq_iff_iff.mpr (by simp)

/-- `size · n` at 32 bits. -/
theorem mulS_eval {size e : Nat} (h13 : env.regs .r13 = BitVec.ofNat 64 size)
    (hdx : (env.regs .rdx).setWidth 32 = BitVec.ofNat 32 e) :
    mulS.eval env = BitVec.ofNat 64 (size * e % 2 ^ 32) := by
  show BinOp.apply .mul .W32 (UnOp.apply .trunc .W32 (env.regs .r13)) (env.regs .rdx) = _
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits]
  rw [hdx, h13]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul]

/-- **The overflow test**: `size · n` or `size · n + tail` past 32 bits. -/
theorem ovfC_eval {size e tail : Nat} (h13 : env.regs .r13 = BitVec.ofNat 64 size)
    (hdx : (env.regs .rdx).setWidth 32 = BitVec.ofNat 32 e)
    (h14 : env.regs .r14 = BitVec.ofNat 64 tail) (hs : size < 2 ^ 32) (he : e < 2 ^ 32)
    (ht : tail < 2 ^ 32) :
    ovfC.eval env = !decide (size * e < 2 ^ 32 ∧ size * e + tail < 2 ^ 32) := by
  have hm := mulS_eval h13 hdx
  have hmul : (SBool.cmp .mulC .W32 (.un .trunc .W32 (.reg .r13)) (.reg .rdx)).eval env =
      decide (2 ^ 32 ≤ size * e) := by
    show CmpOp.apply .mulC .W32 (UnOp.apply .trunc .W32 (env.regs .r13)) (env.regs .rdx) = _
    simp only [CmpOp.apply, UnOp.apply, low, ext, Width.bits]
    rw [hdx, h13]
    simp [BitVec.unsigned]
    have hs' : (size : Int) % 4294967296 = size := Int.emod_eq_of_lt (by omega) (by omega)
    have he' : (e : Int) % 4294967296 = e := Int.emod_eq_of_lt (by omega) (by omega)
    have hc : ((size * e : Nat) : Int) = (size : Int) * e := Int.natCast_mul size e
    rw [hs', he']
    by_cases h : 4294967296 ≤ size * e <;> simp [h] <;> omega
  have hadd : (SBool.cmp .addC .W32 (.reg .r14) mulS).eval env =
      decide (2 ^ 32 ≤ tail + size * e % 2 ^ 32) := by
    show CmpOp.apply .addC .W32 (env.regs .r14) (mulS.eval env) = _
    rw [hm, h14]
    simp only [CmpOp.apply, low, Width.bits]
    simp [BitVec.unsigned]
    by_cases h : 4294967296 ≤ tail + size * e % 4294967296 <;> simp [h] <;> omega
  show (!CmpOp.apply .eq .W8 (BinOp.apply .or .W8
    (BinOp.apply .merge .W8 (mulS.eval env)
      (if (SBool.cmp .addC .W32 (.reg .r14) mulS).eval env then BitVec.ofNat 64 1 else
        BitVec.ofNat 64 0))
    (BinOp.apply .merge .W8 (env.regs .rcx)
      (if (SBool.cmp .mulC .W32 (.un .trunc .W32 (.reg .r13)) (.reg .rdx)).eval env then
        BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0)) = _
  have key : decide (size * e < 2 ^ 32 ∧ size * e + tail < 2 ^ 32) =
      (!decide (2 ^ 32 ≤ size * e) && !decide (2 ^ 32 ≤ tail + size * e % 2 ^ 32)) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  rw [hmul, hadd, key]
  simp only [CmpOp.apply, BinOp.apply, low, Width.bits, E3.Set.low8_replaceLow]
  generalize decide (2 ^ 32 ≤ size * e) = b1
  generalize decide (2 ^ 32 ≤ tail + size * e % 2 ^ 32) = b2
  cases b1 <;> cases b2 <;> decide

/-- **The sum** `size · n + tail`, past no overflow. -/
theorem sumS_eval {size e tail : Nat} (h13 : env.regs .r13 = BitVec.ofNat 64 size)
    (hdx : (env.regs .rdx).setWidth 32 = BitVec.ofNat 32 e)
    (h14 : env.regs .r14 = BitVec.ofNat 64 tail) (ht : tail < 2 ^ 32)
    (hok : size * e < 2 ^ 32 ∧ size * e + tail < 2 ^ 32) :
    sumS.eval env = BitVec.ofNat 64 (size * e + tail) := by
  show BinOp.apply .add .W32 (env.regs .r14) (mulS.eval env) = _
  rw [mulS_eval h13 hdx, h14]
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, low, ext, Width.bits]
  omega

end

/-! ## The handler -/

public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData} {ptr size stop tail : Nat} {si : K}

/-- **At `Mem::get`'s test** (298) or `OutOfMemory` (286), from the entry `m`: memory, RSP and the
direction flag as at `m`, RBP the `Mem`, RAX the cell, RBX `start_inverse`'s lane, R13 `size`,
R14 `tail`, R15 `ptr`. -/
def AtGet (c : Ctx) (m : MachineData) (cell size tail ptr : Nat) (si : K) (st : MachineState) :
    Prop :=
  st.data.dmem = m.dmem ∧ rspOf st.data = rspOf m ∧ st.data.df = m.df ∧
    reg st.data .rbp = c.ma ∧ reg st.data .rax = BitVec.ofNat 64 cell ∧
    reg st.data .rbx = si.lane.toBitVec ∧ reg st.data .r13 = BitVec.ofNat 64 size ∧
    reg st.data .r14 = BitVec.ofNat 64 tail ∧ reg st.data .r15 = BitVec.ofNat 64 ptr

/-- **The cell** (278): from the dispatch, `AtGet` of `fp + end`, at 298 below `MAX_CELLS`, else
at 286. -/
theorem entry_step (hpl : Placed ExecuteMem.code k)
    (H : HintPre c s L i n hp sp (.allocFrames ptr size stop si tail) sid m) {st : MachineState}
    (hD : AtDisp k m 1 ptr size st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtGet c m (s.r.fp + stop) size tail ptr si st' ∧
      (st'.pc = Host.addrOf (k + 298) ∧ s.r.fp + stop < maxCells ∨
        st'.pc = Host.addrOf (k + 286) ∧ maxCells ≤ s.r.fp + stop)) st := by
  obtain ⟨hpc, hd, hrsp, hdf, -, hrbp, hr14, h15, h13⟩ := hD
  obtain ⟨-, -, hstop, htail, hsi⟩ : allocFramesFields m.dmem (hintAt hp i) ptr size stop si tail :=
    H.hint.1
  have hpc' : st.pc = Host.addrOf (k + 278) := hpc
  have hon : On c s L st.data := H.on.congr hd hrsp hdf
  set env := c.env st.data (hintEx hp i) [5] 0 with henv
  have hb5 : env.regions[5]? = some (hintAt hp i, 40) := rfl
  have hb2 : (Sym.ptr 2 0).eval env = c.ma :=
    (eval_ptr (c.env_base_fixed _ _ _ _ (j := 2) rfl) 0).trans (BitVec.add_zero _)
  have hwf : env.WFRo := hon.env_wf_ro (fun e he ↦ by
      rw [hintEx, List.mem_singleton] at he; subst he; rw [hd]; exact H.hint_ok)
    (fun j hj ↦ by simp [hintEx] at hj; subst hj; simp)
  have hm : Match env hintS st.data := by
    refine hon.handler_match (regs := [(.r14, .ptr 5 0), (.rbp, .ptr 2 0)]) (ws := []) (al := [])
      (labs := []) (bd := []) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) ?_ (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact hr14.trans (H.r14.trans ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm)
    · exact hrbp.trans (H.rbp.trans hb2.symm)
  have hl : ∀ {o v w : Nat}, WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 o) w v →
      env.load 5 o w = BitVec.ofNat 64 v := fun hw ↦
    load_of_wordAt (Env.base_eq hb5) (by show WordAt st.data.dmem _ _ _; rw [hd]; exact hw)
  have hfpLt : s.r.fp < 2 ^ 32 := by have := lt_of_wordAt H.on.held.fp; simpa using this
  have hstopLt : stop < 2 ^ 32 := by have := lt_of_wordAt hstop; simpa using this
  have hFp : env.load 0 56 8 = BitVec.ofNat 64 s.r.fp :=
    E3.slot_load (o := 48) (by rw [hd]; exact H.iter.2.2.2.2.1)
  obtain ⟨hC, hV⟩ := cellF_eval hFp (hl hstop) hfpLt hstopLt
  obtain ⟨hw, hmem, hrax, hrbx, hrbp', hr14', hrsp', hr13', hr15'⟩ := e_leaves
  have fin : ∀ st' : MachineState, Match env fE.S0 st'.data →
      AtGet c m (s.r.fp + stop) size tail ptr si st' := by
    intro st' hm'
    obtain ⟨hd', hr', hdf', -⟩ := hon.leaf_quiet hwf hm' hmem hrsp'
    exact ⟨hd'.trans hd, hr'.trans hrsp, hdf'.trans hdf, (hm'.regs .rbp _ hrbp').trans hb2,
      (hm'.regs .rax _ hrax).trans hV,
      (hm'.regs .rbx _ hrbx).trans ((hl hsi).trans (E4.Deref.Modes.lane_ofNat _)),
      (hm'.regs .r13 _ hr13').trans h13, (hm'.regs .r14 _ hr14').trans (hl htail),
      (hm'.regs .r15 _ hr15').trans h15⟩
  refine walk_then hpl hw hwf ⟨trivial, trivial, trivial⟩ hpc' hm
    ⟨fun st' ⟨hm', ⟨hc, _⟩, hpc1⟩ ↦ .done _ ⟨fin st' hm', .inl ⟨hpc1, ?_⟩⟩,
      fun st' ⟨hm', ⟨hc, _⟩, hpc1⟩ ↦ .done _ ⟨fin st' hm', .inr ⟨hpc1, ?_⟩⟩, trivial⟩
  · have hc' : cellFC.eval env = true := hc
    rw [hC] at hc'
    exact of_decide_eq_true hc'
  · have hc' : cellFC.eval env = false := hc
    rw [hC] at hc'
    exact Nat.le_of_not_lt (of_decide_eq_false hc')

/-- **The cell past `MAX_CELLS`** (286): `OutOfMemory` into slot `144` and the error exit. -/
theorem oom_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (H : HintPre c s L i n hp sp (.allocFrames ptr size stop si tail) sid m) {st0 : MachineState}
    (hA : AtGet c m (s.r.fp + stop) size tail ptr si st0) (hpc : st0.pc = Host.addrOf (k + 286))
    (hge : maxCells ≤ s.r.fp + stop) :
    Eventually (step1 Host.exe) (HintPost c k s L (.allocFrames ptr size stop si tail) sid m)
      st0 := by
  obtain ⟨hd0, hrsp0, hdf0, -⟩ := hA
  obtain ⟨hw, h1⟩ := o_leaf
  exact (putSt_at H hd0 hrsp0 hdf0).faultG hpl hE (oo := 144) (of := 464) (op := 72)
    (by decide) (by decide) (by decide) (by decide) hw h1
    (by rw [hd0]; exact H.iter.2.2.2.2.2.1) (by decide) (by decide) (.inl rfl) or_leaves hpc
    (runHint_allocFrames_oom _ _ _ (by omega))

/-! ### The logarithm -/

/-- **At the size's checks** (1628), from the entry `m` at `s`: `PutSt` at `s'` (the `Mem` past
`g_log_below(x, MAX_CELLS)`, its logarithm `e` in EDX), R13 `size`, R14 `tail`, R15 `ptr`. -/
def AtOvf (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (x : K) (size tail ptr : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1628) ∧ ∃ (s' : LS) (e : Nat),
    PutSt c true s L m [] st.data s' st.data ∧
    s.mem.gLogOr x maxCells (.notAGPower x) = .ok (e, s'.mem) ∧ e < maxCells ∧
    (reg st.data .rdx).setWidth 32 = BitVec.ofNat 32 e ∧ reg st.data .r13 = BitVec.ofNat 64 size ∧
    reg st.data .r14 = BitVec.ofNat 64 tail ∧ reg st.data .r15 = BitVec.ofNat 64 ptr

/-- **`in_k`, `span` and `g_log_below`**: from `GotWord` at 1569 of the end's word `v` (past
`AtGet`), `HintPost` with `NotInK` or `NotAGPower`; or `v` in `K` (`x`), `span = x · start_inverse`
not `0`, and `AtOvf`. -/
theorem log_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hlm : MemLogMissSpec c.rt c.S)
    (H : HintPre c s L i n hp sp (.allocFrames ptr size stop si tail) sid m)
    (hlt : s.r.fp + stop < maxCells) {st0 st : MachineState}
    (hA : AtGet c m (s.r.fp + stop) size tail ptr si st0)
    (hG : GotWord c k 1569 st0.data (s.mem.word (s.r.fp + stop)) st)
    (hk : ∀ r ∈ [Reg64.rbx, .r13, .r15], reg st.data r = reg st0.data r) :
    Eventually (step1 Host.exe) (fun st' ↦
      HintPost c k s L (.allocFrames ptr size stop si tail) sid m st' ∨
        ∃ x, inK (s.mem.word (s.r.fp + stop)) = .ok x ∧ x * si ≠ 0 ∧
          AtOvf c k s L m (x * si) size tail ptr st') st := by
  set v := s.mem.word (s.r.fp + stop) with hv
  obtain ⟨hd0, hrsp0, hdf0, hbp0, -, hbx0, h130, h140, h150⟩ := hA
  obtain ⟨hpc, hd, hrsp, hdf, hrbp0, hr140, hwE, hok⟩ := hG
  have hdm : st.data.dmem = m.dmem := hd.trans hd0
  have hon : On c s L st.data := H.on.congr hdm (hrsp.trans hrsp0) (hdf.trans hdf0)
  have P0 : PutSt c true s L m [] st.data s st.data :=
    putSt_at H hdm (hrsp.trans hrsp0) (hdf.trans hdf0)
  have hco := hon.held.co
  set co := idxOf s.hm.gh s.mem.g with hcoDef
  set a := reg st.data .rax with ha
  set env := c.env st.data [(a, 24)] [5] 0 with henv
  have hb5 : env.regions[5]? = some (a, 24) := rfl
  have hb2 : ∀ {d : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64},
      (Sym.ptr 2 0).eval (c.env d ex ro ret) = c.ma := fun {_ _ _ _} ↦
    (eval_ptr (c.env_base_fixed _ _ _ _ (j := 2) rfl) 0).trans (BitVec.add_zero _)
  have hwf : env.WFRo := hon.env_wf_ro (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he; rw [hd]; exact hok)
    (fun j hj ↦ by simp at hj; subst hj; simp)
  have hm : Match env sWordF st.data := by
    refine hon.handler_match (regs := [(.rax, .ptr 5 0), (.rbp, .ptr 2 0)])
      (ws := []) (al := []) (labs := []) (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm
    · exact hrbp0.trans (hbp0.trans hb2.symm)
  have hl : ∀ {o w : Nat}, WordAt st0.data.dmem (a + BitVec.ofNat 64 o) 8 w →
      env.load 5 o 8 = BitVec.ofNat 64 w := fun hw ↦
    load_of_wordAt (Env.base_eq hb5) (by show WordAt st.data.dmem _ _ _; rw [hd]; exact hw)
  have h0 : env.load 5 0 8 = BitVec.ofNat 64 v.c0.lane.toNat :=
    hl (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hwE.1)
  have h8 : env.load 5 8 8 = BitVec.ofNat 64 v.c1.lane.toNat := hl hwE.2.1
  have h16 : env.load 5 16 8 = BitVec.ofNat 64 v.c2.lane.toNat := hl hwE.2.2
  have hkc := notKC_eval h8 h16
  have h14 : reg st.data .r14 = BitVec.ofNat 64 tail := hr140.trans h140
  have hbx : reg st.data .rbx = si.lane.toBitVec := (hk .rbx (by simp)).trans hbx0
  have h13 : reg st.data .r13 = BitVec.ofNat 64 size := (hk .r13 (by simp)).trans h130
  have h15 : reg st.data .r15 = BitVec.ofNat 64 ptr := (hk .r15 (by simp)).trans h150
  obtain ⟨hw, ⟨w0mem, w0rsp, w0keep⟩, w0bp, w0cx⟩ := w_leaves
  refine walk_then hpl hw hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, trivial⟩
  all_goals obtain ⟨P1, -⟩ := P0.quietD hwf hm1 w0mem w0rsp
  · -- `NotInK` (7152).
    have h' : notKC.eval env = true := hc1.1
    unfold notKC at h'
    rw [hkc] at h'
    have hnk : ¬ (v.c1 = 0 ∧ v.c2 = 0) := fun hh ↦ by
      rw [decide_eq_true hh] at h'; exact absurd h' (by decide)
    have hi : inK v = .error (.notInK v) := by simp only [inK, hnk, ↓reduceIte]; rfl
    obtain ⟨hwN, hN1⟩ := n_leaf
    exact (P1.faultG hpl hE (oo := 144) (of := 464) (op := 40) (by decide) (by decide)
      (by decide) (by decide) hwN hN1 P1.on.prog (by decide) (by decide) (.inr rfl) nr_leaves
      hpc1 (runHint_allocFrames_inK _ _ _ hlt hi)).mono fun _ h ↦ .inl h
  -- In `K`: the product (1575).
  have h' : notKC.eval env = false := hc1.1
  unfold notKC at h'
  rw [hkc] at h'
  have hkK : v.c1 = 0 ∧ v.c2 = 0 := by
    by_contra hh; rw [decide_eq_false hh] at h'; exact absurd h' (by decide)
  have hinK : inK v = .ok v.c0 := by simp only [inK, hkK, and_self, ↓reduceIte]; rfl
  have h1cx : reg st1.data .rcx = v.c0.lane.toBitVec :=
    (hm1.regs .rcx _ w0cx).trans (h0.trans (E4.Deref.Modes.lane_ofNat _))
  have h1bx : reg st1.data .rbx = si.lane.toBitVec :=
    (hm1.regs .rbx _ (w0keep .rbx (by simp))).trans hbx
  have h1bp : reg st1.data .rbp = c.ma := (hm1.regs .rbp _ w0bp).trans hb2
  have h113 : reg st1.data .r13 = BitVec.ofNat 64 size :=
    (hm1.regs .r13 _ (w0keep .r13 (by simp))).trans h13
  have h114 : reg st1.data .r14 = BitVec.ofNat 64 tail :=
    (hm1.regs .r14 _ (w0keep .r14 (by simp))).trans h14
  have h115 : reg st1.data .r15 = BitVec.ofNat 64 ptr :=
    (hm1.regs .r15 _ (w0keep .r15 (by simp))).trans h15
  set y := ProverAsm.FieldE.mul64 v.c0.lane.toBitVec si.lane.toBitVec with hyd
  have hky : kOf y = v.c0 * si := by
    show ProverAsm.FieldE.kOf _ = _
    rw [ProverAsm.FieldE.kOf_mul64, ProverAsm.FieldE.kOf_lane, ProverAsm.FieldE.kOf_lane]
  set env2 := c.env st1.data lookupEx [5] 0 with henv2
  have hwf2 : env2.WFRo := P1.on.lookup_wf 0
  have hm2 : Match env2 E4.Deref.sMul st1.data := P1.on.lookup_match (P1.iter H) 0
  have hy : prodF.eval env2 = y := by
    show (Field.Inv.mulT (.reg .rcx) (.reg .rbx)).eval env2 = _
    rw [Field.Inv.eval_mulT]
    show ProverAsm.FieldE.mul64 (reg st1.data .rcx) (reg st1.data .rbx) = _
    rw [h1cx, h1bx]
  have hz : zeroPC.eval env2 = decide (y = 0) := (zeroC_eval prodF).trans (by rw [hy])
  obtain ⟨hwP, ⟨p0mem, p0rsp, p0keep⟩, p0bx⟩ := p_leaves
  refine walk_then hpl hwP hwf2 ⟨trivial, trivial, trivial⟩ hpc1 hm2
    ⟨fun st2 ⟨hm2', hc2, hpc2⟩ ↦ ?_, fun st2 ⟨hm2', hc2, hpc2⟩ ↦ ?_, trivial⟩
  all_goals
    obtain ⟨P2, -⟩ := P1.quietD hwf2 hm2' p0mem p0rsp
    have hc2' : zeroPC.eval env2 = _ := hc2.1
    rw [hz] at hc2'
  · -- `span = 0` (7196): `NotAGPower`.
    have hy0 : y = 0 := of_decide_eq_true hc2'
    have hz0 : v.c0 * si = 0 := by rw [← hky, hy0]; rfl
    obtain ⟨hwZ, hZ1⟩ := z_leaf
    exact (P2.faultG hpl hE (oo := 144) (of := 464) (op := 40) (by decide) (by decide)
      (by decide) (by decide) hwZ hZ1 P2.on.prog (by decide) (by decide) (.inl rfl) zr_leaves
      hpc2 (runHint_allocFrames_zero _ _ _ hlt hinK hz0)).mono fun _ h ↦ .inl h
  -- `span` not `0`: its home slot (1587).
  have hy0 : y ≠ 0 := of_decide_eq_false hc2'
  have hnz : v.c0 * si ≠ 0 := fun h ↦ hy0 (by
    have : (kOf y).lane.toBitVec = y := rfl
    rw [← this, hky, h]; rfl)
  have h2bx : reg st2.data .rbx = y := (hm2'.regs .rbx _ p0bx).trans hy
  have h2bp : reg st2.data .rbp = c.ma := (hm2'.regs .rbp _ (p0keep .rbp (by simp))).trans h1bp
  have h213 : reg st2.data .r13 = BitVec.ofNat 64 size :=
    (hm2'.regs .r13 _ (p0keep .r13 (by simp))).trans h113
  have h214 : reg st2.data .r14 = BitVec.ofNat 64 tail :=
    (hm2'.regs .r14 _ (p0keep .r14 (by simp))).trans h114
  have h215 : reg st2.data .r15 = BitVec.ofNat 64 ptr :=
    (hm2'.regs .r15 _ (p0keep .r15 (by simp))).trans h115
  set env3 := c.env st2.data [] [] 0 with henv3
  have hwf3 : env3.WFRo := P2.on.env_wf (by simp) (by simp) (by simp)
  have hm3 : Match env3 sKey st2.data := by
    refine P2.on.handler_match (regs := [(.rbp, .ptr 2 0)]) (ws := []) (al := []) (labs := [])
      (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_singleton] at hp'
    subst hp'
    exact h2bp.trans hb2.symm
  have hn : env3.load 2 88 8 = BitVec.ofNat 64 co.n := P2.on.l88
  have hyE : (Sym.reg .rbx).eval env3 = y := h2bx
  have hmask : E4.Deref.Modes.maskS.eval env3 = BitVec.ofNat 64 (co.n - 1) := by
    rw [E4.Deref.Modes.maskS_eval (e := co.e) (hn.trans (by rw [hco.pow])), hco.pow]
  obtain ⟨hwH, ⟨h1mem, h1rsp, h1keep⟩, h1bp', h1ax, h1cx', h1dx, h1si, h1r12⟩ := h_leaves
  refine walk_then hpl hwH hwf3 ⟨trivial, trivial, trivial⟩ hpc2 hm3
    ⟨fun st3 ⟨_, hc3, _⟩ ↦ ?_, fun st3 ⟨hm3', _, hpc3⟩ ↦ ?_, trivial⟩
  · -- The home slot's bounds panic: excluded.
    exact absurd (show (E4.Deref.boundC (.reg .rbx)).eval env3 = true from hc3.1)
      (by rw [boundC_false hco hn P2.on.l112]; decide)
  obtain ⟨P3, -⟩ := P2.quietD hwf3 hm3' h1mem h1rsp
  have h3bp : reg st3.data .rbp = c.ma := (hm3'.regs .rbp _ h1bp').trans hb2
  have hk3 : ∀ r ∈ [Reg64.rbx, .r13, .r14, .r15], reg st3.data r = reg st2.data r :=
    fun r hr ↦ hm3'.regs r _ (h1keep r hr)
  -- `NotAGPower` (7272).
  have hnap : ∀ {st' : MachineState} {m1 : MachineData} {s' : LS},
      PutSt c true s L m [] m1 s' st'.data → st'.pc = Host.addrOf (k + 7272) →
      s.mem.gLogOr (v.c0 * si) maxCells (.notAGPower (v.c0 * si)) =
        .error (.notAGPower (v.c0 * si)) →
      Eventually (step1 Host.exe) (fun st'' ↦
        HintPost c k s L (.allocFrames ptr size stop si tail) sid m st'' ∨
          ∃ x, inK v = .ok x ∧ x * si ≠ 0 ∧ AtOvf c k s L m (x * si) size tail ptr st'') st' :=
    fun P hpc hres ↦ by
      obtain ⟨hwX, hX1⟩ := x_leaf
      exact (P.faultG hpl hE (oo := 144) (of := 464) (op := 40) (by decide) (by decide)
        (by decide) (by decide) hwX hX1 P.on.prog (by decide) (by decide) (.inl rfl) xr_leaves
        hpc (runHint_allocFrames_log _ _ _ hlt hinK hnz hres)).mono fun _ h ↦ .inl h
  obtain ⟨hwT, hT0, hT2, hT2cx⟩ := t_leaves
  obtain ⟨hwL, hL0, hL1, hL3, hL3r⟩ := l_leaves
  refine probeP hpl (tR := .rsi) (kR := .rbx) (exR := .rdx) (ks := ks) hwT hwL hT0 ⟨hT2, hT2cx⟩
    hL0 hL1 hL1 ⟨hL3, hL3r⟩ (fun _ _ h he ↦ small2C_eval h he) (by simp [ks]) P3 hpc3
    ((hm3'.regs .rax _ h1ax).trans hmask) ((hm3'.regs .rcx _ h1cx').trans hn)
    ((hm3'.regs .rdx _ h1dx).trans ((shR_eval hco hn _).trans (by rw [hyE])))
    ((hm3'.regs .rsi _ h1si).trans P2.on.l104)
    ((hm3'.regs .r12 _ h1r12).trans ((homeR_eval hco hn _).trans (by rw [hyE])))
    ((hk3 .rbx (by simp)).trans h2bx)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp
      subst hp
      exact h3bp.trans hb2.symm) ?_ ?_
  · -- A miss (1620): `GPow::log_miss(g, span, MAX_CELLS)`.
    intro st4 hpc4 P4 hd4 hk4 hfind
    have hlog := gLogBelow_miss (x := s.mem) (bound := maxCells) hfind
    rw [hky] at hlog
    obtain ⟨hwM, mrdi, mrsi, mrdx⟩ := m_walk
    refine P4.logMiss hpl hlm (kr := [.rbx, .r13, .r14, .r15]) (by decide)
      (fun _ hx ↦ absurd hx List.not_mem_nil) hwM hpc4 mrdi mrsi (b := maxCells) mrdx (by decide)
      (y := y) ((hk4 .rbx (by simp [ks])).trans ((hk3 .rbx (by simp)).trans h2bx))
      (fun st h ↦ .done _ (.inl (.inr h))) fun st5 hpc5 s' P5 hmem5 hret hk5 ↦ ?_
    rw [hky] at hmem5 hret
    set env5 := c.env st5.data [] [] 0 with henv5
    have hwf5 : env5.WFRo := P5.on.env_wf (by simp) (by simp) (by simp)
    have hm5 : Match env5 sNone st5.data :=
      P5.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    have hnone := none2C_eval (env := env5) hret.1
    obtain ⟨hwR, ⟨r0mem, r0rsp, r0keep⟩⟩ := r_leaves
    refine walk_then hpl hwR hwf5 ⟨trivial, trivial, trivial⟩ hpc5 hm5
      ⟨fun st6 ⟨hm6, hc, hpc6⟩ ↦ ?_, fun st6 ⟨hm6, hc, hpc6⟩ ↦ ?_, trivial⟩
    all_goals
      obtain ⟨P6, -⟩ := P5.quietD hwf5 hm6 r0mem r0rsp
      have hc' : E4.Deref.none2C.eval env5 = _ := hc.1
      rw [hnone] at hc'
    · -- `None`: `NotAGPower`.
      have h0' : (s.mem.g.logMiss (v.c0 * si) maxCells).1 = none :=
        Option.isNone_iff_eq_none.mp hc'
      rw [h0'] at hlog
      exact hnap P6 hpc6 (gLogOr_none hlog)
    · -- `Some b`: on at 1628.
      obtain ⟨b, hb⟩ : ∃ b, (s.mem.g.logMiss (v.c0 * si) maxCells).1 = some b := by
        cases h1 : (s.mem.g.logMiss (v.c0 * si) maxCells).1 with
        | none => rw [h1] at hc'; cases hc'
        | some b => exact ⟨b, rfl⟩
      rw [hb] at hlog
      have hk6 : ∀ r ∈ [Reg64.rbx, .rdx, .r13, .r14, .r15], reg st6.data r = reg st5.data r :=
        fun r hr ↦ hm6.regs r _ (r0keep r hr)
      have hkeep : ∀ r ∈ [Reg64.r13, .r14, .r15], reg st6.data r = reg st2.data r := by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;>
          exact (hk6 _ (by simp)).trans ((hk5 _ (by simp)).trans
            ((hk4 _ (by simp [ks])).trans (hk3 _ (by simp))))
      refine .done _ (.inr ⟨v.c0, hinK, hnz, hpc6, s', b, P6.rebase, ?_, logMiss_lt hb, ?_,
        (hkeep .r13 (by simp)).trans h213, (hkeep .r14 (by simp)).trans h214,
        (hkeep .r15 (by simp)).trans h215⟩)
      · rw [hmem5]; exact gLogOr_some hlog
      · rw [hk6 .rdx (by simp)]; exact hret.2 b hb
  · -- Found: its exponent `e`, below `MAX_CELLS` (1628) or not (7272).
    intro st4 e hpe P4 hd4 hk4 h4dx hfind
    have hlog := gLogBelow_found (x := s.mem) (bound := maxCells) hfind
    rw [hky] at hlog
    rcases hpe with ⟨hpc4, he⟩ | ⟨hpc4, he⟩
    · have he' : e < maxCells := he
      simp only [he', ↓reduceIte] at hlog
      have hkeep : ∀ r ∈ [Reg64.r13, .r14, .r15], reg st4.data r = reg st2.data r := by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;>
          exact (hk4 _ (by simp [ks])).trans (hk3 _ (by simp))
      refine .done _ (.inr ⟨v.c0, hinK, hnz, hpc4, s, e, P4.rebase, gLogOr_some hlog, he', ?_,
        (hkeep .r13 (by simp)).trans h213, (hkeep .r14 (by simp)).trans h214,
        (hkeep .r15 (by simp)).trans h215⟩)
      rw [h4dx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have : e < 2 ^ 32 := by have : maxCells = 268435456 := rfl; omega
      omega
    · have he' : ¬ e < maxCells := by show ¬ e < 268435456; omega
      simp only [he', ↓reduceIte] at hlog
      exact hnap P4 hpc4 (gLogOr_none hlog)

/-! ### The size -/

/-- **The size's checks** (1628): from `AtOvf` with the logarithm `e`, `size · e + tail` past 32
bits `OutOfMemory`; else the allocation of that many cells (`alloc_step`). -/
theorem ovf_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hX : MemExtendSpec c.rt c.S) (hN : MemNoteSpec c.rt c.S) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (H : HintPre c s L i n hp sp (.allocFrames ptr size stop si tail) sid m) (hptr : ptr < 2 ^ 32)
    (hsize : size < 2 ^ 32) (htail : tail < 2 ^ 32) (hlt : s.r.fp + stop < maxCells) {x : K}
    (hx : inK (s.mem.word (s.r.fp + stop)) = .ok x) (hnz : x * si ≠ 0) {st : MachineState}
    (hA : AtOvf c k s L m (x * si) size tail ptr st) :
    Eventually (step1 Host.exe) (HintPost c k s L (.allocFrames ptr size stop si tail) sid m)
      st := by
  obtain ⟨hpc, s', e, P, hlog, he, hdx, h13, h14, h15⟩ := hA
  have he32 : e < 2 ^ 32 := by have : maxCells = 268435456 := rfl; omega
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := P.on.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sNone st.data :=
    P.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hc := ovfC_eval (env := env) h13 hdx h14 hsize he32 htail
  obtain ⟨hw, ⟨v0mem, v0rsp, v0keep⟩, v013, v0bp⟩ := v_leaves
  refine walk_then hpl hw hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, trivial⟩
  all_goals
    obtain ⟨P1, -⟩ := P.quietD hwf hm1 v0mem v0rsp
    have hc1' : ovfC.eval env = _ := hc1.1
    rw [hc] at hc1'
  · -- An overflow: `OutOfMemory`.
    have hov : ¬ (size * e < 2 ^ 32 ∧ size * e + tail < 2 ^ 32) := fun hh ↦ by
      simp at hc1'; omega
    obtain ⟨hwV, hV1⟩ := v1_leaf
    exact P1.faultG hpl hE (oo := 144) (of := 464) (op := 40) (by decide) (by decide)
      (by decide) (by decide) hwV hV1 P1.on.prog (by decide) (by decide) (.inl rfl) v1r_leaves
      hpc1 (runHint_allocFrames_ovf _ _ _ hlt hx hnz hlog hov)
  -- The allocation of `size · e + tail` cells.
  have hok : size * e < 2 ^ 32 ∧ size * e + tail < 2 ^ 32 :=
    ⟨by simp at hc1'; omega, by simp at hc1'; omega⟩
  have h113 : reg st1.data .r13 = BitVec.ofNat 64 (size * e + tail) :=
    (hm1.regs .r13 _ v013).trans (sumS_eval h13 hdx h14 htail hok)
  have h1bp : reg st1.data .rbp = c.ma :=
    (hm1.regs .rbp _ v0bp).trans ((eval_ptr (c.env_base_fixed _ _ _ _ (j := 2) rfl) 0).trans
      (BitVec.add_zero _))
  refine alloc_step hpl hE hX hN hG hC hSp H (s := s') (ptr := ptr) (size := size * e + tail)
    ⟨P1.rebase, (hm1.regs .r15 _ (v0keep .r15 (by simp))).trans h15, h113, h1bp, hptr, hok.2⟩
    ((runHint_allocFrames_ok _ _ _ hlt hx hnz hlog hok).trans (by rw [P.same.1])) hpc1

/-! ### The handler -/

/-- **`AllocFrames`'s handler** (`RHint`'s tag `1`), given the callees' contracts. -/
theorem hintOk_allocFrames {K : MemWalkKit} {rt : Runtime} {S : Nat}
    (hE : ExecErrorNewAllocSpec rt S) (hX : MemExtendSpec rt S) (hN : MemNoteSpec rt S)
    (hG : MemGrowSpec rt S) (hC : MemConflictSpec rt S) (hSp : MemSpreadSpec rt S)
    (hlm : MemLogMissSpec rt S) : HintOk K rt S 1 := by
  intro k hpl c s L i n hp sp h sid m hK hrt hS ht H
  subst hK hrt hS
  obtain ⟨ptr, size, stop, si, tail, rfl⟩ :
      ∃ ptr size stop si tail, h = .allocFrames ptr size stop si tail := by
    cases h <;> simp [hintTag] at ht
    exact ⟨_, _, _, _, _, rfl⟩
  have hF : allocFramesFields m.dmem (hintAt hp i) ptr size stop si tail := H.hint.1
  have hpLt : ptr < 2 ^ 32 := by have := lt_of_wordAt hF.1; simpa using this
  have hsLt : size < 2 ^ 32 := by have := lt_of_wordAt hF.2.1; simpa using this
  have htLt : tail < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.2.1; simpa using this
  refine (disp_step hpl H (by simp [ht]) (by simp [ht]) hF.1 hF.2.1).bind fun st hD ↦ ?_
  rw [ht] at hD
  refine (entry_step hpl H hD).bind fun st0 ⟨hA, hpc0⟩ ↦ ?_
  rcases hpc0 with ⟨hpc0, hlt⟩ | ⟨hpc0, hge⟩
  · obtain ⟨hd0, hrsp0, hdf0, hbp0, hrax0, -⟩ := id hA
    have hon0 : On c s L st0.data := H.on.congr hd0 hrsp0 hdf0
    refine (get_wordG hpl get_walks hon0 (hp := hp) (i := i) (fun h ↦ absurd h (by decide)) hbp0
      (by rw [hd0]; exact H.hint_ok) (iE := 286)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, hrax0, .inl ⟨hpc0, hlt⟩⟩ hpc0 hlt).bind fun st1 h1 ↦ ?_
    rcases h1 with hstop | ⟨hG1, hk1⟩
    · exact .done _ (.inr hstop)
    refine (log_step hpl hE hlm H hlt hA hG1 hk1).bind fun st2 h2 ↦ ?_
    rcases h2 with hpost | ⟨x, hx, hnz, hA2⟩
    · exact .done _ hpost
    exact ovf_step hpl hE hX hN hG hC hSp H hpLt hsLt htLt hlt hx hnz hA2
  · exact oom_step hpl hE H hA hpc0 hge

#guard_axioms runHint_allocFrames_oom
#guard_axioms runHint_allocFrames_inK
#guard_axioms runHint_allocFrames_zero
#guard_axioms runHint_allocFrames_log
#guard_axioms runHint_allocFrames_ovf
#guard_axioms runHint_allocFrames_ok
#guard_axioms cellF_eval
#guard_axioms ovfC_eval
#guard_axioms sumS_eval
#guard_axioms entry_step
#guard_axioms oom_step
#guard_axioms log_step
#guard_axioms ovf_step
#guard_axioms hintOk_allocFrames

end

end ProverX64V3Clmul.Execute.WalkMem.E2.AllocFrames
