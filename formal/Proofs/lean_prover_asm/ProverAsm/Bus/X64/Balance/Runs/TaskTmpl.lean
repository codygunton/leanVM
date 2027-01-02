module

public import ProverAsm.Bus.X64.Balance.Runs.LevelSyms
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Heavy

/-!
# The loop that collects the tasks in `leaf::prove_balance` (directives 2280 to 2431): the templates

Each walk has its own ghosts, `18` and on; a template names only the words that its walk reads.

| Template | From | To |
| --- | --- | --- |
| `tkA` | 2280 | the first call of the tasks' `next` |
| `tkB` | 2281, its return | 2315: there is a task, and RCX is the number of the others |
| `tkC` | 2315 | the call of `__rust_alloc` |
| `tkD` | 2340, its return | 2347, or a refusal |
| `tkE` | 2347 | 2380, the loop's head, with the first task in the buffer |
| `tkF` | 2380 | the next call of `next` |
| `tkG` | 2385, its return | 2426: no task; 2372: the buffer has room; 2390: it has none |
| `tkH` | 2390 | the call of `do_reserve_and_handle` |
| `tkI` | 2424, its return | 2372 |
| `tkJ` | 2372 | 2380, with the task in the buffer |
| `tkK` | 2426 | 2431 |
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Whir.Rec.Kit
open ProverAsm.Contract.Bus.Rows
open ProverAsm.Contract.Bus.BalanceCallees (tasksNextLabel)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq add_eq mul_eq)

@[expose] public section

/-- A pointer to the code offset `o`. -/
def frP (o : Nat) : Sym := .ptr 0 ((o + 8 : Nat) : Int)

/-- The nineteen words from `o`, the ghosts from `g`: a tasks' iterator. -/
def itW (o g : Nat) : List Write := (List.range 19).map fun j ↦ Whir.Rec.Kit.fw (o + 8 * j) (.var (g + j))

/-- The three words from `o`, the ghosts from `g`: a task. -/
def taskW (o g : Nat) : List Write := (List.range 3).map fun j ↦ Whir.Rec.Kit.fw (o + 8 * j) (.var (g + j))

def tkA : Cut2 := levTmpl 2280 [(.rdi, frP 1136), (.rsi, frP 1392)] [] 2281
def tkB : Cut2 := levTmpl 2281 [] (Whir.Rec.Kit.fw 1136 (.var 18) :: itW 1392 30) 0
def tkC (o : Nat) : Cut2 := levTmpl 2315 [(.rcx, .var 18), (.rax, .var 19), (.rdx, frP o)] [] 2340
/-- The cut template with one more region, the 24 bytes at the ghost `n`. -/
def withSlot (A : Cut2) (n : Nat) : Cut2 := { A with rs := A.rs ++ [(n, 24)] }
def tkE : Cut2 := withSlot (levTmpl 2347 [(.rbx, .ptr 1 0), (.r12, .var 19)] (taskW 1144 20 ++ itW 1392 30) 0) 18
def tkF : Cut2 := levTmpl 2380 [(.r15, frP 2080), (.r12, frP 272)] [] 2385
def tkG : Cut2 := levTmpl 2385 [(.r14, .var 19)] [Whir.Rec.Kit.fw 2080 (.var 18), Whir.Rec.Kit.fw 248 (.var 20)] 0
def tkH : Cut2 := levTmpl 2390 [(.rsi, .var 18)] (itW 272 30) 2424
def tkI : Cut2 := levTmpl 2424 [] [Whir.Rec.Kit.fw 256 (.var 18)] 0
def tkJ : Cut2 := { withSlot (levTmpl 2372 [(.rbp, .var 19), (.rbx, .var 20), (.r14, .var 21), (.r13, frP 2088)] (taskW 2088 22) 0) 18 with
  aliases := [(.bin .add .W64 (.var 19) (.var 20), (1, -24))] }
def tkK : Cut2 := { levTmpl 2426 [] (taskW 248 18) 0 with bounds := [alignFactAt 0 (848 + 8) 16] }

def tkCuts : List Nat := [2281, 2305, 2315, 2327, 2340, 2347, 2372, 2380, 2385, 2390, 2424, 2426, 2431]

/-! ## The values -/

/-- The low byte of a word. -/
def b1 (i : Nat) : Sym := .un (.bytes 0 1) .W64 (.var i)

/-- There is no task: the result's tag is not `1`. -/
def noneC : SBool := .not (.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 18)) (.lit 1))

/-- There is no iterator at the back, of the iterator whose words are the ghosts `30` and on; none at the front. -/
def backC : SBool := .cmp .eq .W8 (.un (.zext .W8) .W32 (b1 48)) (.lit 2)
def backC' : SBool := .cmp .eq .W8 (b1 48) (.lit 2)
def frontC : SBool := .cmp .eq .W8 (b1 42) (.lit 2)

/-- The steps that the front iterator has left. -/
def satS : Sym := .ite (.not (.cmp .addC .W64 (.lit 0) (.var 40))) (.var 40) (.lit 18446744073709551615)

/-- And one more, as the reserve's caller computes it. -/
def moreS : Sym :=
  let x : Sym := .ite (.cmp .addC .W64 (.lit 0) (.var 40)) (.bin .add .W64 (.lit 18446744073709551615) (.lit 1)) (.bin .add .W64 (.var 40) (.lit 1))
  .ite (.cmp .eq .W64 x (.lit 0)) (.lit 18446744073709551615) x

/-- The number of tasks that the first buffer is for. -/
def oneS : Sym := .ite (.not (.cmp .eq .W64 (.bin .add .W64 (.var 18) (.lit 1)) (.lit 0))) (.bin .add .W64 (.var 18) (.lit 1)) (.lit 18446744073709551615)

/-- The first buffer's capacity. -/
def tcapS : Sym := .ite (.not (.cmp .ult .W64 oneS (.lit 5))) oneS (.lit 4)

/-- Its bytes. -/
def tsizeS : Sym := .bin .add .W64 (.bin .mul .W64 tcapS (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 tcapS (.lit 8)) (.lit 2))

def tkD : Cut2 := levTmpl 2340 [(.rax, .var 20), (.r12, tcapS), (.r15, .lit 8)] [] 2332

/-! ## The checks of the leaves -/

def has (c : SBool) (b : Bool) (lf : Leaf) : Bool := lf.conds.contains (c, b)

def regIs (lf : Leaf) (r : Reg64) (v : Sym) : Bool := lf.S.reg r == some v

/-- The leaf is in the body, it wrote only `lim`, and the registers `rs` are as at the start. -/
def still (lim : List (Nat × Nat × Nat)) (rs : List Reg64) (lf : Leaf) : Bool := regIs lf .rsp (.ptr 0 8) && writesWithin lf.S lim && rs.all fun r ↦ regIs lf r (.reg r)

/-- The leaf calls `l`. -/
def calls (l : Label) (ret : Nat) (lim : List (Nat × Nat × Nat)) (rs : List Reg64) (lf : Leaf) : Bool :=
  lf.stop == .call l ret && regIs lf .rsp (.ptr 0 0) && writesWithin lf.S lim && rs.all fun r ↦ regIs lf r (.reg r)

/-- The registers that the loop keeps. -/
def loopRegs : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

def tkALf (lf : Leaf) : Bool := calls tasksNextLabel 2281 [(0, 0, 8)] [] lf && regIs lf .rdi (frP 1136) && regIs lf .rsi (frP 1392)

def tkBLf (lf : Leaf) : Bool :=
  (has noneC true lf && (match lf.stop with | .at _ => true | _ => false)) || ((match lf.stop with | .at _ => true | _ => false) && has backC false lf) ||
    (lf.stop == .at 2315 && still [] [] lf && (regIs lf .rdx (frP 272) || regIs lf .rdx (frP 2080)) &&
      ((has frontC true lf && regIs lf .rcx (.lit 0)) || (has frontC false lf && regIs lf .rcx satS)))

def tkCLim : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 280, 288), (0, 2088, 2096)]

def tkCCall (o : Nat) (lf : Leaf) : Bool := callTo (tkC o) tkD 20 rustAllocLabel [] lf && regIs lf .rdi tsizeS && regIs lf .rsi (.lit 8) && writesWithin lf.S tkCLim

def tkCZero (lf : Leaf) : Bool := tested tsizeS false lf && (match lf.stop with | .at _ => true | _ => false)

def tkCOver (lf : Leaf) : Bool :=
  has (.or (.cmp .ult .W64 oneS (.lit 384307168202282325)) (.cmp .eq .W64 oneS (.lit 384307168202282325))) false lf && lf.stop == .at 2327

def tkDNew (lf : Leaf) : Bool := lf.stop == .at 2347 && tested (.var 20) true lf && still [] [] lf && regIs lf .rbx (.var 20) && regIs lf .r12 tcapS

def tkDNull (lf : Leaf) : Bool := lf.stop == .call rawVecHandleErrorLabel 2332 && tested (.var 20) false lf && regIs lf .rdi (.lit 8)

/-- The words that the leaf has in the frame and in the slot. -/
def wordsAre (A : Cut2) (r : Nat) (ws : List (Nat × Sym)) (lf : Leaf) : Bool := ws.all fun w ↦ hasWord A lf.S r w.1 w.2

def tkELim : List (Nat × Nat × Nat) := [(0, 280, 432), (0, 256, 280), (1, 0, 24)]

def tkELf (lf : Leaf) : Bool :=
  lf.stop == .at 2380 && still tkELim [] lf && regIs lf .rbx (.ptr 1 0) && regIs lf .rbp (.lit 0) && regIs lf .r12 (frP 272) && regIs lf .r13 (frP 2088) && regIs lf .r14 (.lit 2) && regIs lf .r15 (frP 2080) &&
    wordsAre tkE 0 ((List.range 19).map fun j ↦ (280 + 8 * j, .var (30 + j))) lf && wordsAre tkE 0 [(256, .var 19), (264, .ptr 1 0), (272, .lit 1)] lf && wordsAre tkE 1 [(0, .var 20), (8, .var 21), (16, .var 22)] lf

def tkFLf (lf : Leaf) : Bool :=
  calls tasksNextLabel 2385 [(0, 0, 8)] [.rbx, .rbp, .r13, .r14] lf && regIs lf .rdi (frP 2080) && regIs lf .rsi (frP 272) && regIs lf .r12 (frP 272) && regIs lf .r15 (frP 2080)

def roomC : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.var 19) (.lit 18446744073709551615)) (.var 20))

def tkGLf (lf : Leaf) : Bool :=
  still [] (.rbx :: .rbp :: .r12 :: .r13 :: [.r15]) lf && regIs lf .r14 (.var 19) && ((lf.stop == .at 2426 && has noneC true lf) || (lf.stop == .at 2372 && has noneC false lf && has roomC true lf) ||
    (lf.stop == .at 2390 && has noneC false lf && has roomC false lf && regIs lf .rsi (.bin .add .W64 (.var 19) (.lit 18446744073709551615))))

def tkHLim : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 856, 864), (0, 2408, 2416)]

def tkHLf (lf : Leaf) : Bool :=
  calls ProverAsm.Statement.RawVec.coreReserveSym 2424 tkHLim loopRegs lf && (has backC' false lf || (regIs lf .rdi (frP 248) && regIs lf .rsi (.var 18) && regIs lf .rcx (.lit 8) && regIs lf .r8 (.lit 24) &&
    ((has frontC true lf && regIs lf .rdx (.lit 1)) || (has frontC false lf && regIs lf .rdx moreS))))

def tkILf (lf : Leaf) : Bool := lf.stop == .at 2372 && still [] loopRegs lf && regIs lf .rbx (.var 18)

def tkJLim : List (Nat × Nat × Nat) := [(0, 272, 280), (1, 0, 24)]

def tkJLf (lf : Leaf) : Bool :=
  lf.stop == .at 2380 && still tkJLim [.r12, .r15] lf && regIs lf .rbx (.var 20) && regIs lf .rbp (.bin .add .W64 (.lit 24) (.var 19)) && regIs lf .r13 (frP 2088) && regIs lf .r14 (.bin .add .W64 (.var 21) (.lit 1)) &&
    wordsAre tkJ 0 [(272, .var 21)] lf && wordsAre tkJ 1 [(0, .var 22), (8, .var 23), (16, .var 24)] lf

def tkKLim : List (Nat × Nat × Nat) := [(0, 856, 880)]

def tkKLf (lf : Leaf) : Bool := lf.stop == .at 2431 && still tkKLim [] lf && regIs lf .r12 (.var 20) && wordsAre tkK 0 [(856, .var 18), (864, .var 19), (872, .var 20)] lf

/-- The leaf is at a cut, or at a call that returns to the directive that `A` names. -/
def stopOk (A : Cut2) (lf : Leaf) : Bool := match lf.stop with
  | .at _ => true
  | .call _ r => r == A.ret
  | _ => false

/-- Each leaf of the walk from `A` is as `p` says. -/
def tkOk (A : Cut2) (p : Leaf → Bool) : Bool := match run balanceCode jumpTargets tkCuts A.i A.S with
  | some lv => lv.all fun lf ↦ stopOk A lf && p lf
  | none => false

end

public section

theorem tkOk_run {A : Cut2} {p : Leaf → Bool} (h : tkOk A p = true) : ∃ lv, run balanceCode jumpTargets tkCuts A.i A.S = some lv ∧ ∀ lf ∈ lv, stopOk A lf = true ∧ p lf = true := by
  unfold tkOk at h
  split at h
  · rename_i lv hw
    exact ⟨lv, hw, fun lf hlf ↦ Bool.and_eq_true_iff.mp (List.all_eq_true.mp h lf hlf)⟩
  · cases h

theorem tkA_walk : tkOk tkA tkALf = true := by decide +kernel
theorem tkB_walk : tkOk tkB tkBLf = true := by decide +kernel
theorem tkC_walk : ∀ o ∈ [272, 2080], tkOk (tkC o) (fun lf ↦ tkCCall o lf || tkCZero lf || tkCOver lf) = true := by decide +kernel
theorem tkD_walk : tkOk tkD (fun lf ↦ tkDNew lf || tkDNull lf) = true := by decide +kernel
theorem tkE_walk : tkOk tkE tkELf = true := by decide +kernel
theorem tkF_walk : tkOk tkF tkFLf = true := by decide +kernel
theorem tkG_walk : tkOk tkG tkGLf = true := by decide +kernel
theorem tkH_walk : tkOk tkH tkHLf = true := by decide +kernel
theorem tkI_walk : tkOk tkI tkILf = true := by decide +kernel
theorem tkJ_walk : tkOk tkJ tkJLf = true := by decide +kernel
theorem tkK_walk : tkOk tkK tkKLf = true := by decide +kernel

/-! ## The values -/

section
variable [Kraken.Labels] {env : Env}

theorem has_eval {c : SBool} {b : Bool} {lf : Leaf} (h : has c b lf = true) (hc : CondsOk env lf.conds) : c.eval env = b := mem_of_allOf hc (List.contains_iff_mem.mp h)

omit [Kraken.Labels] in
theorem low_byte (x : BitVec 64) : (UnOp.apply (.bytes 0 1) .W64 x).toNat = x.toNat % 256 := by
  simp [UnOp.apply, NativeRustcX64.Sym.bytesOf]
  omega

theorem c_byte2 (i : Nat) : (SBool.cmp .eq .W8 (b1 i) (.lit 2)).eval env = decide ((env.vars i).toNat % 256 = 2) := by
  have h := low_byte (env.vars i)
  simp only [SBool.eval, Sym.eval, b1]
  generalize UnOp.apply (.bytes 0 1) .W64 (env.vars i) = y at h ⊢
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [CmpOp.apply, beq_iff_eq, ← BitVec.toNat_inj, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem front_eval : frontC.eval env = decide ((env.vars 42).toNat % 256 = 2) := c_byte2 42

theorem back_eval' : backC'.eval env = decide ((env.vars 48).toNat % 256 = 2) := c_byte2 48

theorem back_eval : backC.eval env = decide ((env.vars 48).toNat % 256 = 2) := by
  have h := low_byte (env.vars 48)
  simp only [backC, SBool.eval, Sym.eval, b1]
  generalize UnOp.apply (.bytes 0 1) .W64 (env.vars 48) = y at h ⊢
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [CmpOp.apply, UnOp.apply, beq_iff_eq, ← BitVec.toNat_inj, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem none_eval {b : Bool} (h : env.vars 18 = if b then 1 else 0) : noneC.eval env = !b := by
  simp only [noneC, SBool.eval, Sym.eval, h]
  cases b <;> rfl

omit [Kraken.Labels] in
theorem carry0 {x : BitVec 64} : CmpOp.apply .addC .W64 (BitVec.ofNat 64 0) x = false := by
  simp [CmpOp.apply, low, Width.bits, BitVec.unsigned]

theorem sat_eval : satS.eval env = env.vars 40 := by
  simp only [satS, Sym.eval, SBool.eval, carry0]
  rfl

theorem more_eval (h : (env.vars 40).toNat < 2 ^ 40) : (moreS.eval env).toNat = (env.vars 40).toNat + 1 := by
  simp only [moreS, Sym.eval, SBool.eval, carry0, add_eq, cmp_eq]
  have e : (env.vars 40 + BitVec.ofNat 64 1).toNat = (env.vars 40).toNat + 1 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn : env.vars 40 + BitVec.ofNat 64 1 ≠ BitVec.ofNat 64 0 := fun h0 ↦ by rw [h0] at e; simp at e
  simp [hn, e]

theorem one_eval (h : (env.vars 18).toNat < 2 ^ 40) : (oneS.eval env).toNat = (env.vars 18).toNat + 1 := by
  simp only [oneS, Sym.eval, SBool.eval, add_eq, cmp_eq]
  have e : (env.vars 18 + BitVec.ofNat 64 1).toNat = (env.vars 18).toNat + 1 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn : env.vars 18 + BitVec.ofNat 64 1 ≠ BitVec.ofNat 64 0 := fun h0 ↦ by rw [h0] at e; simp at e
  simp [hn, e]

theorem tcap_eval (h : (env.vars 18).toNat < 2 ^ 40) : (tcapS.eval env).toNat = max 4 ((env.vars 18).toNat + 1) := by
  have h1 := one_eval h
  simp only [tcapS, Sym.eval, SBool.eval, ProverAsm.Bus.X64.LayoutOf.DyingNext.cmp_ult, h1, BitVec.toNat_ofNat]
  by_cases h2 : (env.vars 18).toNat + 1 < 5
  · simp [h2]; omega
  · simp [h2, h1]; omega

theorem tsize_eval (h : (env.vars 18).toNat < 2 ^ 40) : (tsizeS.eval env).toNat = 24 * max 4 ((env.vars 18).toNat + 1) := by
  have h1 := tcap_eval h
  simp only [tsizeS, Sym.eval, add_eq, mul_eq, BitVec.toNat_add, BitVec.toNat_mul, h1, BitVec.toNat_ofNat]
  omega

theorem room_eval : roomC.eval env = decide ((env.vars 19 + BitVec.ofNat 64 18446744073709551615) ≠ env.vars 20) := by
  simp only [roomC, SBool.eval, Sym.eval, add_eq, cmp_eq]
  rw [Bool.eq_iff_iff]
  simp

end

end

end ProverAsm.Bus.X64.Balance.CutState
