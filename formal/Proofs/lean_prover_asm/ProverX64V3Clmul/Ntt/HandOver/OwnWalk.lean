module

public import ProverX64V3Clmul.Ntt.HandOver.Spec
public import ProverX64V3Clmul.Ntt.HandOver.Lift
public import Elf.X64.Sym.Cfg.Acc

/-!
# `hand_over`'s closure: its own code's walks, within its accesses

The walks of `Spec`, `Loop` and `Call`, cut at the sink's entry and taken under any step relation `tr` that
takes every step reading only the own code's reads `Ctx.ORd` (the frame and the job's regions) and writing only
its writes `Ctx.OWr` (the frame). The sink's call is not in them: `taskW` stops at the sink's entry, and `retW`
starts at the call's return. The trampoline's own part of the pool's `CodeSteps` (`Transform.ValHoOwn`) runs them
under `SegStepIn`.

The machine in the loop (`LoopAt`) carries no claim's run (no `Head.acc`): only the registers, the frame's
bytes from `8`, the job's words (`HoArgs.Env`) and the frame mapped. Its hypotheses (`Ctx.WOk`, `CCtx.WOk`) are
`Ctx.Ok`'s and `CCtx.Ok`'s that the walks read.

- `taskW`: from task `t`'s head to a stop entry (the division by zero's panic) or the sink's entry for `t`
  (`CallW`: the call's registers, the return address `ret` in the frame's first word, no other byte changed);
- `retW`: from the call's return to the next task's head, or the loop's exit after the claim's last task;
- `entryW`: from the closure's entry to the claim's first task's head (the pushes);
- `exitW`: from the loop's exit to the closure's return (the pops).
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters
open ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0 (code)

@[expose] public section

/-! ## Walks under a step relation -/

section
variable [Host] {Rd Wr : BitVec 64 → Prop} {tr : MachineState → (MachineState → Prop) → Prop}
  {env : Env} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- **`walk_cases` under a step relation `tr`** that takes every step within `Rd` and `Wr`, which hold `env`'s
regions. -/
theorem walk_casesR (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) (hp : Placed code k) {i : Nat}
    {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop} (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Eventually tr R st') :
    Eventually tr R st :=
  Eventually.thenR hlift
    (walk_casesAcc (R := fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st') hp hw hwf hret hRd hWr hpc hm
      fun lf hlf _ h ↦ .done _ ⟨lf, hlf, h⟩)
    fun _ ⟨lf, hlf, h⟩ ↦ cont lf hlf _ h

/-- **`div r` under a step relation `tr`** that takes every step within `Rd` and `Wr` (`step_divAcc`). -/
theorem step_divR (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) {S : SState} {m : MachineData}
    {w : Width} (hw : w = .W32 ∨ w = .W64) {r : Reg64} {k : Nat} (hk : [divDir w r].IsInfixAt Host.prog k)
    (hm : Match env S m) (hrdx : low w (m.regs.get64 .rdx) = 0) (hb : low w (m.regs.get64 r) ≠ 0) {i j : Nat}
    (hq : env.vars i = udivW w (m.regs.get64 .rax) (m.regs.get64 r))
    (hrm : env.vars j = umodW w (m.regs.get64 .rax) (m.regs.get64 r)) {R : MachineState → Prop}
    (cont : ∀ st, st.pc = Host.addrOf (k + 1) → Match env (afterDiv i j S) st.data → Eventually tr R st) :
    Eventually tr R ⟨m, Host.addrOf k⟩ :=
  Eventually.thenR hlift (step_divAcc hw hk hm hrdx hb hq hrm) fun st h ↦ cont st h.1 h.2

end

/-! ## The own code's accesses -/

namespace Ctx

variable (x : Ctx)

/-- **The own code's reads**: the frame and the job's regions. -/
def ORd (q : BitVec 64) : Prop := InRange x.F x.L.fsz q ∨ InRegions x.rs q

/-- **The own code's writes**: the frame. -/
def OWr (q : BitVec 64) : Prop := InRange x.F x.L.fsz q

end Ctx

section
variable {x : Ctx}

/-- The frame's region is the own code's writes. -/
theorem frame_owr {r : Nat} {b : BitVec 64} {n : Nat} (hb : [(x.F, x.L.fsz)][r]? = some (b, n)) {i : Nat}
    (hi : i < n) : x.OWr (b + BitVec.ofNat 64 i) := by
  cases r with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact inRange_add' hi
  | succ r => simp at hb

variable [Host] {k : Nat} {d : MachineData}

/-- The head's regions are the own code's reads. -/
theorem headEnv_rd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (x.headEnv k d).regions[r]? = some (b, n) →
    ∀ i < n, x.ORd (b + BitVec.ofNat 64 i) := by
  intro r b n hb i hi
  change x.regionsH[r]? = some (b, n) at hb
  rw [regionsH_eq] at hb
  cases r with
  | zero =>
    rw [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inl (inRange_add' hi)
  | succ r =>
    rw [List.getElem?_cons_succ] at hb
    exact .inr (inRegions_of_tail ⟨(b, n), (regionsH_tail _ (List.mem_of_getElem? hb)).1, inRange_add' hi⟩)

/-- The head's writable region is the own code's writes. -/
theorem headEnv_wr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (x.headEnv k d).regions[r]? = some (b, n) →
    r ∉ (x.headEnv k d).roRegions → ∀ i < n, x.OWr (b + BitVec.ofNat 64 i) := by
  intro r b n hb hr i hi
  change x.regionsH[r]? = some (b, n) at hb
  change r ∉ [1, 2, 3, 4, 5, 6, 7] at hr
  have hr8 : r < 8 := (List.getElem?_eq_some_iff.mp hb).1
  obtain rfl : r = 0 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
  rw [regionsH_eq, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact inRange_add' hi

end

/-! ## The walks' hypotheses and the machine in the loop -/

/-- **What the own code's walks need of the loop's context** (`Ctx.Ok`'s numbers and frame, the frame off all
the job's regions). -/
structure Ctx.WOk (x : Ctx) : Prop where
  lr : x.lr ≤ 63
  dvdHeld : 2 ^ x.lr ∣ x.held
  fh : x.firstRow + x.held < 2 ^ 64
  nw : ∀ r ∈ x.rs, NoWrap r.1 r.2
  stop_le : x.c.stop ≤ x.held / 2 ^ x.lr
  fsz8 : 8 ≤ x.L.fsz
  frNw : x.F.toNat + x.L.fsz ≤ 2 ^ 64
  frRs : ∀ i < x.L.fsz, ¬ InRegions x.rs (x.F + BitVec.ofNat 64 i)

/-- **The machine in the loop**, at task `t` with the task's register `n` (`t` at the head, `t + inc` at the
sink's call's return): `Head`'s registers and frame, the job's words, the frame mapped. -/
structure LoopAt (x : Ctx) (t n : Nat) (d : MachineData) : Prop where
  lo : x.c.start ≤ t
  hi : t < x.c.stop
  rc : reg d x.L.cR = BitVec.ofNat 64 n
  rb : reg d x.L.bR = BitVec.ofNat 64 x.c.stop
  re : reg d x.L.eR = x.e
  rsp : reg d .rsp = x.F + 8#64
  saved : x.Saved3 d
  frame : x.FrameAt d.dmem
  env : x.Env d.dmem
  frMapped : ∀ i < x.L.fsz, (d.dmem.get? (x.F + BitVec.ofNat 64 i)).isSome
  df : d.df = false

/-- **At the sink's entry for task `t`**, from the head's machine `d`: the call's registers (`SinkCallAt`'s:
the sink's data, the block's first row, the rows' address and count), RSP the frame's base, its first word the
return address `ret`, the loop's registers, no byte but that word changed. -/
structure CallW [Host] (x : Ctx) (k t : Nat) (d mc : MachineData) : Prop where
  c0 : x.chunk ≠ 0
  rdi : reg mc .rdi = x.s.data
  rsi : reg mc .rsi = BitVec.ofNat 64 (x.first t)
  rdx : reg mc .rdx = x.w + BitVec.ofNat 64 (8 * (t * (x.numNtts * 2 ^ x.lr)))
  rcx : reg mc .rcx = BitVec.ofNat 64 x.chunk
  rsp : rspOf mc = x.F
  regs : ∀ r ∈ [Reg64.rbp, .r12, .r13, x.L.bR], reg mc r = reg d r
  rc : reg mc x.L.cR = BitVec.ofNat 64 (t + x.L.inc.toNat)
  re : reg mc x.L.eR = x.e
  same : SameOutside d.dmem mc.dmem (InRange x.F 8)
  kept : Kept d.dmem mc.dmem
  df : mc.df = false
  ret : retOf mc = Host.addrOf (k + x.L.ret)

/-! ## The job's words and numbers -/

section
variable {x : Ctx}

theorem env_len_lt {d : DataMem} (hE : x.Env d) : x.len < 2 ^ 64 := hE.1.2.2.2.2.2.2.1
theorem env_chunk_lt {d : DataMem} (hE : x.Env d) : x.chunk < 2 ^ 64 := hE.1.2.2.2.2.2.1.1

namespace Ctx.WOk
variable (h : x.WOk)
include h

theorem len_eq : x.len = x.held / 2 ^ x.lr * x.chunk := by
  obtain ⟨q, hq⟩ := h.dvdHeld
  rw [HoArgs.len, HoArgs.chunk, hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  rw [Nat.mul_comm (2 ^ x.lr) q, Nat.mul_assoc, Nat.mul_comm (2 ^ x.lr) x.numNtts]

theorem mul_lt_held {t : Nat} (ht : t < x.held / 2 ^ x.lr) : t * 2 ^ x.lr < x.held := by
  obtain ⟨q, hq⟩ := h.dvdHeld
  rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)] at ht
  rw [hq, Nat.mul_comm (2 ^ x.lr) q]
  exact Nat.mul_lt_mul_of_pos_right ht (Nat.two_pow_pos _)

theorem chunk_le {t : Nat} (ht : t < x.held / 2 ^ x.lr) : t * x.chunk + x.chunk ≤ x.len := by
  rw [h.len_eq]
  have := Nat.mul_le_mul_right x.chunk (show t + 1 ≤ x.held / 2 ^ x.lr by omega)
  rw [Nat.succ_mul] at this
  exact this

theorem div_eq (hc : x.chunk ≠ 0) : x.len / x.chunk = x.held / 2 ^ x.lr := by
  rw [h.len_eq, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hc)]

theorem mod_eq : x.len % x.chunk = 0 := by
  rw [h.len_eq, Nat.mul_mod_left]

theorem frame_toNat {i : Nat} (hi : i < x.L.fsz) : (x.F + BitVec.ofNat 64 i).toNat = x.F.toNat + i := by
  have := h.frNw
  rw [toNat_add_ofNat _ _ (by omega)]

variable [Host] {k : Nat}

/-- **The head's environment is well formed**, the job's words and the frame in memory. -/
theorem headEnv_wf {d : MachineData} (hE : x.Env d.dmem)
    (hfm : ∀ i < x.L.fsz, (d.dmem.get? (x.F + BitVec.ofNat 64 i)).isSome) : (x.headEnv k d).WFRo := by
  have hF := h.frNw
  have h8 := h.fsz8
  refine Env.wf_of_ro (allOf_of_forall fun q hq ↦ ?_) ?_
  · change q ∈ x.regionsH at hq
    rw [regionsH_eq] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hfm, by unfold NoWrap; omega⟩
    · obtain ⟨hmem, -⟩ := regionsH_tail q hq
      exact ⟨fun _ hi ↦ hE.rs_mapped ⟨q, List.mem_of_mem_tail hmem, inRange_add' hi⟩,
        h.nw q (List.mem_of_mem_tail hmem)⟩
  · intro r r' b b' n n' hr hne h1 h2
    change x.regionsH[r]? = some (b, n) at h1
    change x.regionsH[r']? = some (b', n') at h2
    have hr8 : r < 8 := (List.getElem?_eq_some_iff.mp h1).1
    change r ∉ [1, 2, 3, 4, 5, 6, 7] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain rfl : r = 0 := by omega
    obtain ⟨r'', rfl⟩ : ∃ r'', r' = r'' + 1 := ⟨r' - 1, by omega⟩
    rw [regionsH_eq, List.getElem?_cons_zero, Option.some.injEq] at h1
    rw [regionsH_eq, List.getElem?_cons_succ] at h2
    obtain ⟨hmem, hpos⟩ := regionsH_tail _ (List.mem_of_getElem? h2)
    cases h1
    exact apart_of_ne hF (by omega) hpos fun i hi j hj he ↦
      h.frRs i hi ⟨(b', n'), List.mem_of_mem_tail hmem, he ▸ inRange_add' hj⟩

omit h in
/-- **The job's words at the head**, read from the job's words in memory. -/
theorem head_loads (hlr : x.lr ≤ 63) {d : MachineData} (hE : x.Env d.dmem) :
    (x.headEnv k d).load 1 0 8 = x.clp ∧ (x.headEnv k d).load 1 8 8 = x.view ∧
    (x.headEnv k d).load 2 0 8 = x.w ∧ (x.headEnv k d).load 2 8 8 = BitVec.ofNat 64 x.chunk ∧
    (x.headEnv k d).load 2 16 8 = BitVec.ofNat 64 x.len ∧ (x.headEnv k d).load 3 0 8 = x.hs ∧
    (x.headEnv k d).load 4 0 8 = x.s.data ∧ (x.headEnv k d).load 4 8 8 = x.s.vtable ∧
    (x.headEnv k d).load 4 16 8 = x.pf ∧ (x.headEnv k d).load 4 24 8 = x.pl ∧
    (x.headEnv k d).load 5 0 8 = BitVec.ofNat 64 x.firstRow ∧ (x.headEnv k d).load 6 0 1 = BitVec.ofNat 64 x.lr ∧
    (x.headEnv k d).load 7 0 8 = x.s.entry.toBitVec := by
  obtain ⟨⟨-, he0, he8, hc, hv0, hv8, hv16⟩, hw, hpf, hpl, -, hvt⟩ := hE
  have hU : ∀ {r o n : Nat} {a : BitVec 64}, (x.headEnv k d).base r = a →
      UsizeAt d.dmem (a + BitVec.ofNat 64 o) n → (x.headEnv k d).load r o 8 = BitVec.ofNat 64 n :=
    fun hb hu ↦ load_usize (by rw [hb]; exact hu)
  have z : ∀ {a : BitVec 64} {n : Nat}, UsizeAt d.dmem a n → UsizeAt d.dmem (a + BitVec.ofNat 64 0) n :=
    fun hu ↦ by rw [add_ofNat_zero]; exact hu
  have hw' : ∀ q ∈ [(0, x.s.data.toNat), (8, x.s.vtable.toNat), (16, x.pf.toNat), (24, x.pl.toNat)],
      UsizeAt d.dmem (x.hs + BitVec.ofNat 64 q.1) q.2 := hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU (r := 1) (o := 0) rfl (z he0), ofNat_toNat']
  · rw [hU (r := 1) (o := 8) rfl he8, ofNat_toNat']
  · rw [hU (r := 2) (o := 0) rfl (z hv0), ofNat_toNat']
  · rw [hU (r := 2) (o := 8) rfl hv8]; rfl
  · rw [hU (r := 2) (o := 16) rfl hv16]; rfl
  · rw [hU (r := 3) (o := 0) rfl (z hc), ofNat_toNat']
  · rw [hU (r := 4) (o := 0) rfl (hw' (0, x.s.data.toNat) (by simp)), ofNat_toNat']
  · rw [hU (r := 4) (o := 8) rfl (hw' (8, x.s.vtable.toNat) (by simp)), ofNat_toNat']
  · rw [hU (r := 4) (o := 16) rfl (hw' (16, x.pf.toNat) (by simp)), ofNat_toNat']
  · rw [hU (r := 4) (o := 24) rfl (hw' (24, x.pl.toNat) (by simp)), ofNat_toNat']
  · rw [hU (r := 5) (o := 0) rfl (z hpf)]
  · exact load_byte (r := 6) hpl (by omega)
  · rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show BitVec.ofNat 64 (wordOf d.dmem (x.vtSlot + BitVec.ofNat 64 0) 8) = _
    rw [add_ofNat_zero, show wordOf d.dmem x.vtSlot 8 = x.s.entry.toBitVec.toNat from hvt.1.2, ofNat_toNat']

/-- **The head's machine is `headS`'s.** -/
theorem match_head {t n : Nat} {d : MachineData} (hd : LoopAt x t n d) : Match (x.headEnv k d) x.L.headS d := by
  obtain ⟨l1, l2, -, -, -, l3, -, l4, l5, l6, -, -, -⟩ := head_loads (k := k) h.lr hd.env
  have z : ∀ a : BitVec 64, a = a + BitVec.ofInt 64 0 := fun a ↦ (BitVec.add_zero a).symm
  refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial
    ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · show reg d .rsp = x.F + BitVec.ofInt 64 8
    rw [hd.rsp]; rfl
  · show reg d x.L.eR = x.e + BitVec.ofInt 64 0
    rw [hd.re]; exact z _
  · show (x.headEnv k d).load 1 8 8 = x.view + BitVec.ofInt 64 0
    rw [l2]; exact z _
  · show (x.headEnv k d).load 1 0 8 = x.clp + BitVec.ofInt 64 0
    rw [l1]; exact z _
  · show (x.headEnv k d).load 3 0 8 = x.hs + BitVec.ofInt 64 0
    rw [l3]; exact z _
  · show (x.headEnv k d).load 4 16 8 = x.pf + BitVec.ofInt 64 0
    rw [l5]; exact z _
  · show (x.headEnv k d).load 4 24 8 = x.pl + BitVec.ofInt 64 0
    rw [l6]; exact z _
  · show (x.headEnv k d).load 4 8 8 = x.s.vtable + BitVec.ofNat 64 vtableCall + BitVec.ofInt 64 (-40)
    rw [l4, BitVec.add_assoc, show BitVec.ofNat 64 vtableCall + BitVec.ofInt 64 (-40) = 0#64 by decide,
      BitVec.add_zero]

/-- The chunk's test. -/
theorem zeroC_eval {d : MachineData} (hE : x.Env d.dmem) : zeroC.eval (x.headEnv k d) = decide (x.chunk = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((x.headEnv k d).load 2 8 8) ((x.headEnv k d).load 2 8 8))
    (BitVec.ofNat 64 0) = _
  rw [(head_loads (k := k) h.lr hE).2.2.2.1]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  exact ProverX64V3Clmul.Calib.eq_ofNat (env_chunk_lt hE) (by decide)

/-- The 32-bit division's test: the window's words and the chunk below `2^32`. -/
theorem smallC_eval {d : MachineData} (hE : x.Env d.dmem) (hs : smallC.eval (x.headEnv k d) = true) :
    x.len < 2 ^ 32 ∧ x.chunk < 2 ^ 32 := by
  obtain ⟨-, -, -, lc, ll, -⟩ := head_loads (k := k) h.lr hE
  change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64
    ((x.headEnv k d).load 2 16 8) ((x.headEnv k d).load 2 8 8)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true at hs
  rw [lc, ll] at hs
  have hsh : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, hsh, beq_iff_eq] at hs
  have := congrArg BitVec.toNat hs
  have hl := env_len_lt hE
  have hc := env_chunk_lt hE
  change ((BitVec.ofNat 64 x.len ||| BitVec.ofNat 64 x.chunk) >>> 32).toNat = (0#64).toNat at this
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hl, Nat.shiftRight_eq_div_pow] at this
  have h1 : x.len ≤ x.len ||| x.chunk := Nat.left_le_or
  have h2 : x.chunk ≤ x.len ||| x.chunk := by rw [Nat.or_comm]; exact Nat.left_le_or
  simp at this
  omega

/-- The task is one of the chunks: the division's count of them is past it. -/
theorem inC_eval {t : Nat} {d : MachineData} (hd : LoopAt x t t d) (hc0 : x.chunk ≠ 0) :
    x.L.inC.eval (x.headEnv k d) = true := by
  have hq : (x.headEnv k d).vars 0 = BitVec.ofNat 64 (x.held / 2 ^ x.lr) := by
    show x.divVars 0 = _; simp only [Ctx.divVars, ↓reduceIte, h.div_eq hc0]
  have hr : (x.headEnv k d).vars 1 = BitVec.ofNat 64 0 := by
    show x.divVars 1 = _; simp only [Ctx.divVars, Nat.one_ne_zero, ↓reduceIte, h.mod_eq]
  have h1 := hd.hi; have h2 := h.stop_le; have h3 := Nat.div_le_self x.held (2 ^ x.lr); have h4 := h.fh
  show CmpOp.apply .ult .W64 ((x.headEnv k d).regs x.L.cR) (nS.eval (x.headEnv k d)) = true
  rw [nS_eval hq hr, show (x.headEnv k d).regs x.L.cR = BitVec.ofNat 64 t from hd.rc,
    ProverX64V3Clmul.Calib.ult_ofNat (by omega) (by omega)]
  simp only [decide_eq_true_eq]
  omega

end Ctx.WOk

end

/-! ## A task: from the head to the sink's entry -/

section
variable [Host] {x : Ctx} {code : List Directive} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

/-- **The sink's entry**, from the callAt leaf of a division's walk (`HoSite.callOk`): `CallW`. -/
theorem callW_of (h : x.WOk) {t : Nat} {d : MachineData} (hd : LoopAt x t t d) (hc0 : x.chunk ≠ 0) {S : SState}
    (hS : x.L.callOk S = true) {st : MachineState} (hm : Match (x.headEnv k d) S st.data)
    (hpc : Stop.Ok (x.headEnv k d) k st (.callAt (.load 7 0 8) x.L.ret)) :
    st.pc = x.s.entry ∧ CallW x k t d st.data := by
  have hwf := h.headEnv_wf (k := k) hd.env hd.frMapped
  obtain ⟨-, -, lw, lc, ll, -, ldata, -, -, -, lfr, llr, lent⟩ := Ctx.WOk.head_loads (k := k) h.lr hd.env
  simp only [HoSite.callOk, Bool.and_eq_true, beq_iff_eq] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrdi, hrsi⟩, hrdx⟩, hrcx⟩, hrsp⟩, hrbp⟩, hr12⟩, hr13⟩, hrb⟩, hre⟩, hrc⟩, hmem⟩ := hS
  obtain ⟨mc, pc⟩ := st
  change Match (x.headEnv k d) S mc at hm
  have hstop := h.stop_le
  have hcount : t < x.held / 2 ^ x.lr := by have := hd.hi; omega
  have hlr := h.lr
  have hfh := h.fh
  have hcl := h.chunk_le hcount
  have hlen := env_len_lt hd.env
  have hch := env_chunk_lt hd.env
  have hchunk : x.chunk = x.numNtts * 2 ^ x.lr := rfl
  have hrcd : (x.headEnv k d).regs x.L.cR = BitVec.ofNat 64 t := hd.rc
  have hFn := h.frNw; have h8 := h.fsz8
  refine ⟨?_, hc0, (hm.regs _ _ hrdi).trans ldata, (hm.regs _ _ hrsi).trans ?_, (hm.regs _ _ hrdx).trans ?_,
    (hm.regs _ _ hrcx).trans ?_, (hm.regs _ _ hrsp).trans (BitVec.add_zero _), fun r hr ↦ ?_,
    (hm.regs _ _ hrc).trans ?_, (hm.regs _ _ hre).trans (BitVec.add_zero _), fun p hp' ↦ ?_, hm.kept_ro hwf,
    hm.df.trans hd.df, hpc.2⟩
  · have h1 : pc = Int64.ofBitVec ((x.headEnv k d).load 7 0 8) := hpc.1
    rw [h1, lent, Int64.ofBitVec_toBitVec]
  · show BinOp.apply .add .W64 ((x.headEnv k d).load 5 0 8) (BinOp.apply .shl .W64 ((x.headEnv k d).regs x.L.cR)
      ((Sym.un (.zext .W8) .W32 (.load 6 0 1)).eval (x.headEnv k d))) = _
    rw [lfr, eval_zext8' llr (by omega), hrcd, shl_ofNat _ hlr, add_ofNat]
    rfl
  · show BinOp.apply .add .W64 ((x.headEnv k d).load 2 0 8) (BinOp.apply .shl .W64
      (BinOp.apply .mul .W64 ((x.headEnv k d).load 2 8 8) ((x.headEnv k d).regs x.L.cR)) (BitVec.ofNat 64 3)) = _
    rw [lw, lc, hrcd, mul_ofNat, shl_ofNat _ (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 2
    rw [← hchunk]
    ring
  · show (if (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg x.L.cR)))
      (.load 2 8 8)).not.eval (x.headEnv k d) then (Sym.load 2 8 8).eval (x.headEnv k d)
      else (Sym.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg x.L.cR))).eval
        (x.headEnv k d)) = _
    have hsub : (Sym.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg x.L.cR))).eval
        (x.headEnv k d) = BitVec.ofNat 64 (x.len - x.chunk * t) := by
      show BinOp.apply .sub .W64 ((x.headEnv k d).load 2 16 8)
        (BinOp.apply .mul .W64 ((x.headEnv k d).load 2 8 8) ((x.headEnv k d).regs x.L.cR)) = _
      rw [ll, lc, hrcd, mul_ofNat, sub_ofNat (by rw [Nat.mul_comm]; omega) hlen]
    have hc : (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg x.L.cR)))
        (.load 2 8 8)).not.eval (x.headEnv k d) = true := by
      show (!CmpOp.apply .ult .W64 ((Sym.bin .sub .W64 (.load 2 16 8)
        (.bin .mul .W64 (.load 2 8 8) (.reg x.L.cR))).eval (x.headEnv k d)) ((x.headEnv k d).load 2 8 8)) = true
      have hle : x.chunk ≤ x.len - x.chunk * t := by rw [Nat.mul_comm]; omega
      rw [hsub, lc, ProverX64V3Clmul.Calib.ult_ofNat (by omega) hch]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
      exact hle
    simp only [hc, ↓reduceIte]
    exact lc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hm.regs _ _ hrbp
    · exact hm.regs _ _ hr12
    · exact hm.regs _ _ hr13
    · exact hm.regs _ _ hrb
  · unfold HoSite.cCall
    cases x.L.inc
    · rw [Bool.toNat_false, Nat.add_zero]
      exact hrcd
    · show BinOp.apply .add .W64 ((x.headEnv k d).regs x.L.cR) (BitVec.ofNat 64 1) = _
      rw [hrcd, add_ofNat, Bool.toNat_true]
  · exact hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp' (by
      rw [hmem, List.mem_singleton] at hw
      subst hw
      change x.regionsH[0]? = some (b, sz) at hb
      simp only [Ctx.regionsH, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
      simp only at h1 h2
      omega)

/-- **From the division on**: the walk to the sink's entry (`divOk`). -/
theorem after_divW (h : x.WOk) (C : HoCode code x.L) (hp : Placed code k)
    (hlift : ∀ s P, step1Acc x.ORd x.OWr Host.exe s P → tr s P) {t : Nat} {d : MachineData}
    (hd : LoopAt x t t d) (hc0 : x.chunk ≠ 0) {i : Nat} {lv : List Leaf} {S0 : SState}
    (hw : run code C.jt C.cuts i S0 = some lv) (hok : x.L.divOk lv = true) {st : MachineState}
    (hm : Match (x.headEnv k d) S0 st.data) (hpc : st.pc = Host.addrOf (k + i)) :
    Eventually tr (fun st' ↦ AtStop st' ∨ (st'.pc = x.s.entry ∧ CallW x k t d st'.data)) st := by
  have hwf := h.headEnv_wf (k := k) hd.env hd.frMapped
  have hlv : ∀ lf ∈ lv, lf.stop = .callAt (.load 7 0 8) x.L.ret ∧
      ((x.L.inLeaf lf.conds = true ∧ x.L.callOk lf.S = true) ∨ x.L.outLeaf lf.conds = true) := fun lf hlf ↦ by
    have := List.all_eq_true.mp hok lf hlf
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
    exact this
  refine walk_casesR hlift hp hw hwf (fun lf hlf ↦ by rw [(hlv lf hlf).1]; rfl) headEnv_rd headEnv_wr hpc hm
    fun lf hlf st' ⟨hm', hc', hpc'⟩ ↦ ?_
  obtain ⟨hs, hk | hk⟩ := hlv lf hlf
  · rw [hs] at hpc'
    exact .done _ (.inr (callW_of h hd hc0 hk.2 hm' hpc'))
  · have h1 : x.L.inC.eval (x.headEnv k d) = false := by
      unfold HoSite.outLeaf at hk
      simp only [Bool.or_eq_true] at hk
      exact cond_false hc' hk
    rw [h.inC_eval hd hc0] at h1
    cases h1

/-- **A task's own code**, from its head: a stop entry (the division by zero's panic), or the sink's entry for
task `t` (`CallW`). -/
theorem taskW (h : x.WOk) (C : HoCode code x.L) (hp : Placed code k)
    (hlift : ∀ s P, step1Acc x.ORd x.OWr Host.exe s P → tr s P) {t : Nat} {st : MachineState}
    (hd : LoopAt x t t st.data) (hpc : st.pc = Host.addrOf (k + x.L.head)) :
    Eventually tr (fun st' ↦ AtStop st' ∨ (st'.pc = x.s.entry ∧ CallW x k t st.data st'.data)) st := by
  have hwf := h.headEnv_wf (k := k) hd.env hd.frMapped
  have hm := h.match_head (k := k) hd
  obtain ⟨-, -, -, lc, ll, -⟩ := Ctx.WOk.head_loads (k := k) h.lr hd.env
  have hz := h.zeroC_eval (k := k) hd.env
  have hokH := C.okH
  simp only [headOk, Bool.and_eq_true, beq_iff_eq] at hokH
  obtain ⟨⟨⟨⟨⟨⟨hrspP, hax32⟩, hr832⟩, hdx32⟩, hax64⟩, hr864⟩, hdx64⟩ := hokH
  have hFn := h.frNw; have h8 := h.fsz8
  refine Cfg.walk_thenR hlift hp C.wH hwf ⟨trivial, trivial, trivial, trivial⟩ headEnv_rd headEnv_wr hpc hm
    ⟨?_, ?_, ?_, trivial⟩
  · -- The chunk `0`: the panic.
    intro st1 ⟨hm1, _, hpc1⟩
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept_ro hwf
    have hwf4 : (x.stEnv k st1.data).WF :=
      Env.wf_of ⟨⟨fun i hi ↦ hk1 _ (hd.frMapped i hi), by unfold NoWrap; omega⟩, trivial⟩
        (List.pairwise_singleton _ _)
    have hm4 : Match (x.stEnv k st1.data) x.L.retS st1.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hm1.regs _ _ hrspP).trans rfl, trivial⟩ trivial trivial trivial
    refine walk_casesR hlift hp C.wP hwf4.toWFRo (fun lf hlf ↦ ?_)
      (fun r b n hb i hi ↦ .inl (frame_owr hb hi)) (fun r b n hb _ i hi ↦ frame_owr hb hi) hpc1 hm4
      fun lf hlf st' ⟨_, _, hpc'⟩ ↦ ?_
    · have := List.all_eq_true.mp C.okP lf hlf
      revert this
      cases lf.stop with
      | call l i =>
        intro this
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
        show (x.stEnv k st1.data).ret = _
        rw [this.2]
        rfl
      | _ => intro this; cases this
    · have := List.all_eq_true.mp C.okP lf hlf
      revert this hpc'
      cases lf.stop with
      | call l i =>
        intro hpc' this
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
        exact .done _ (.inl ⟨l, this.1, hpc'.1⟩)
      | _ => intro _ this; cases this
  · -- The 32-bit division.
    intro ⟨m1, pc1⟩ ⟨hm1, hc1, hpc1⟩
    change pc1 = _ at hpc1
    subst hpc1
    have hs := h.smallC_eval (k := k) hd.env hc1.1
    have hc0 : x.chunk ≠ 0 := by
      have h1 : zeroC.eval (x.headEnv k st.data) = false := hc1.2.1
      rw [hz] at h1; simpa using h1
    have hl32 := hs.1
    have hc32 := hs.2
    have hr8 : m1.regs.get64 .r8 = BitVec.ofNat 64 x.chunk := (hm1.regs _ _ hr832).trans lc
    have hax : m1.regs.get64 .rax = UnOp.apply .trunc .W32 (BitVec.ofNat 64 x.len) :=
      (hm1.regs _ _ hax32).trans (by show UnOp.apply .trunc .W32 ((x.headEnv k st.data).load 2 16 8) = _; rw [ll])
    have hlow : ∀ v, v < 2 ^ 32 → (low .W32 (BitVec.ofNat 64 v)).toNat = v := fun v hv ↦ by
      rw [toNat_low, BitVec.toNat_ofNat]; simp only [Width.bits]; omega
    have hlowt : (low .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x.len))).toNat = x.len := by
      simp only [UnOp.apply]; rw [toNat_low, toNat_ext, toNat_low, BitVec.toNat_ofNat]; simp only [Width.bits]; omega
    exact step_divR hlift (i := 0) (j := 1) (Or.inl rfl) (NativeRustcX64.Sym.Cfg.placed_infix hp C.c32) hm1
      (by rw [hm1.regs _ _ hdx32]; rfl) (by
        rw [hr8]; intro h0; have := congrArg BitVec.toNat h0; rw [hlow _ hc32] at this; exact hc0 this)
      (by
        show x.divVars 0 = _
        simp only [Ctx.divVars, ↓reduceIte]
        rw [udivW, hax, hr8, hlowt, hlow _ hc32])
      (by
        show x.divVars 1 = _
        simp only [Ctx.divVars, Nat.one_ne_zero, ↓reduceIte]
        rw [umodW, hax, hr8, hlowt, hlow _ hc32])
      fun st2 hpc2 hm2 ↦ after_divW h C hp hlift hd hc0 C.w32 C.ok32 hm2 hpc2
  · -- The 64-bit division.
    intro ⟨m1, pc1⟩ ⟨hm1, hc1, hpc1⟩
    change pc1 = _ at hpc1
    subst hpc1
    have hc0 : x.chunk ≠ 0 := by
      have h1 : zeroC.eval (x.headEnv k st.data) = false := hc1.2.1
      rw [hz] at h1; simpa using h1
    have hr8 : m1.regs.get64 .r8 = BitVec.ofNat 64 x.chunk := (hm1.regs _ _ hr864).trans lc
    have hax : m1.regs.get64 .rax = BitVec.ofNat 64 x.len := (hm1.regs _ _ hax64).trans ll
    have hl := env_len_lt hd.env
    have hc := env_chunk_lt hd.env
    exact step_divR hlift (i := 0) (j := 1) (Or.inr rfl) (NativeRustcX64.Sym.Cfg.placed_infix hp C.c64) hm1
      (by rw [hm1.regs _ _ hdx64]; rfl) (by
        rw [hr8, low_W64]; intro h0; have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at this; exact hc0 this)
      (by
        show x.divVars 0 = _
        simp only [Ctx.divVars, ↓reduceIte]
        rw [udivW, hax, hr8, low_W64, low_W64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hc])
      (by
        show x.divVars 1 = _
        simp only [Ctx.divVars, Nat.one_ne_zero, ↓reduceIte]
        rw [umodW, hax, hr8, low_W64, low_W64, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hc])
      fun st2 hpc2 hm2 ↦ after_divW h C hp hlift hd hc0 C.w64 C.ok64 hm2 hpc2

/-! ## After the sink's call: to the next head or the loop's exit -/

/-- **After the sink's call**, from its return (`ret`): the walk to the next task's head or, after the claim's
last task, to the loop's exit. No byte changes. -/
theorem retW (h : x.WOk) (C : HoCode code x.L) (hp : Placed code k)
    (hlift : ∀ s P, step1Acc x.ORd x.OWr Host.exe s P → tr s P) {t : Nat} {st : MachineState}
    (hd : LoopAt x t (t + x.L.inc.toNat) st.data) (hpc : st.pc = Host.addrOf (k + x.L.ret)) :
    Eventually tr (fun st' ↦ st'.data.dmem = st.data.dmem ∧
      ((st'.pc = Host.addrOf (k + x.L.head) ∧ LoopAt x (t + 1) (t + 1) st'.data) ∨
        (st'.pc = Host.addrOf (k + x.L.exit) ∧ x.c.stop = t + 1 ∧ LoopAt x t (t + 1) st'.data))) st := by
  have hFn := h.frNw; have h8 := h.fsz8
  have hwf3 : (x.retEnv st.data).WF :=
    Env.wf_of ⟨⟨hd.frMapped, by unfold NoWrap; omega⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm3 : Match (x.retEnv st.data) x.L.retS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf st.data = x.F + BitVec.ofInt 64 8
      exact hd.rsp, trivial⟩ trivial trivial trivial
  have hca : x.L.cAfter.eval (x.retEnv st.data) = BitVec.ofNat 64 (t + 1) := by
    unfold HoSite.cAfter
    have ec2 := hd.rc
    revert ec2
    cases x.L.inc
    · intro ec2
      show BinOp.apply .add .W64 (reg st.data x.L.cR) (BitVec.ofNat 64 1) = _
      rw [ec2, Bool.toNat_false, Nat.add_zero, add_ofNat]
    · intro ec2
      rw [Bool.toNat_true] at ec2
      exact ec2
  have hstop : x.c.stop < 2 ^ 64 := by
    have := h.stop_le; have := Nat.div_le_self x.held (2 ^ x.lr); have := h.fh; omega
  have hcond : x.L.lastC.eval (x.retEnv st.data) = decide (x.c.stop = t + 1) := by
    show CmpOp.apply .eq .W64 (reg st.data x.L.bR) (x.L.cAfter.eval (x.retEnv st.data)) = _
    rw [hd.rb, hca, ProverX64V3Clmul.Calib.eq_ofNat hstop (by have := hd.hi; omega)]
  have hok : ∀ lf ∈ C.lvR, lf.S.mem = [] ∧ lf.S.reg .rsp = some (.ptr 0 8) ∧
      (∀ r ∈ [Reg64.rbp, .r12, .r13, x.L.bR, x.L.eR], lf.S.reg r = some (.reg r)) ∧
      lf.S.reg x.L.cR = some x.L.cAfter ∧
      ((((lf.conds == [(x.L.lastC, true)]) = true ∨ (lf.conds == [(x.L.lastC.not, false)]) = true) ∧
          lf.stop = .at x.L.exit) ∨
        (((lf.conds == [(x.L.lastC, false)]) = true ∨ (lf.conds == [(x.L.lastC.not, true)]) = true) ∧
          lf.stop = .at x.L.head)) := fun lf hlf ↦ by
    have := List.all_eq_true.mp C.okR lf hlf
    simp only [Bool.and_eq_true, Bool.or_eq_true] at this
    obtain ⟨⟨⟨⟨hmem, hrsp⟩, hregs⟩, hcR⟩, hcase⟩ := this
    refine ⟨beq_iff_eq.mp hmem, beq_iff_eq.mp hrsp, fun r hr ↦ beq_iff_eq.mp (List.all_eq_true.mp hregs r hr),
      beq_iff_eq.mp hcR, ?_⟩
    rcases hcase with ⟨hc, hs⟩ | ⟨hc, hs⟩
    · exact .inl ⟨hc, beq_iff_eq.mp hs⟩
    · exact .inr ⟨hc, beq_iff_eq.mp hs⟩
  refine walk_casesR hlift hp C.wR hwf3.toWFRo (fun lf hlf ↦ ?_)
    (fun r b n hb i hi ↦ .inl (frame_owr hb hi)) (fun r b n hb _ i hi ↦ frame_owr hb hi) hpc hm3
    fun lf hlf st4 ⟨hm4, hc4, hpc4⟩ ↦ ?_
  · rcases (hok lf hlf).2.2.2.2 with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs] <;> trivial
  obtain ⟨hmem, hrsp, hk, hcR, hcase⟩ := hok lf hlf
  have hd4 : st4.data.dmem = st.data.dmem := hm4.dmem_eq hwf3 hmem
  have hreg : ∀ r ∈ [Reg64.rbp, .r12, .r13, x.L.bR, x.L.eR], reg st4.data r = reg st.data r :=
    fun r hr ↦ hm4.regs _ _ (hk r hr)
  have hsv : x.Saved3 st4.data := fun r hr ↦ by
    rw [hreg r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl | rfl <;> simp)]
    exact hd.saved r hr
  have hrsp4 : reg st4.data .rsp = x.F + 8#64 := (hm4.regs _ _ hrsp).trans rfl
  have hrc4 : reg st4.data x.L.cR = BitVec.ofNat 64 (t + 1) := (hm4.regs _ _ hcR).trans hca
  have hrb4 : reg st4.data x.L.bR = BitVec.ofNat 64 x.c.stop := (hreg _ (by simp)).trans hd.rb
  have hre4 : reg st4.data x.L.eR = x.e := (hreg _ (by simp)).trans hd.re
  have hfr : x.FrameAt st4.data.dmem := by rw [hd4]; exact hd.frame
  have henv : x.Env st4.data.dmem := by rw [hd4]; exact hd.env
  have hfm : ∀ i < x.L.fsz, (st4.data.dmem.get? (x.F + BitVec.ofNat 64 i)).isSome := by rw [hd4]; exact hd.frMapped
  have hdf : st4.data.df = false := hm4.df.trans hd.df
  refine .done _ ⟨hd4, ?_⟩
  rcases hcase with ⟨hc, hs⟩ | ⟨hc, hs⟩
  · -- The last task: the loop's exit.
    have hlast : x.c.stop = t + 1 := by
      have h1 := cond_true hc4 hc
      rw [hcond] at h1
      simpa using h1
    rw [hs] at hpc4
    exact .inr ⟨hpc4, hlast, ⟨hd.lo, hd.hi, hrc4, hrb4, hre4, hrsp4, hsv, hfr, henv, hfm, hdf⟩⟩
  · -- The next task's head.
    have hnext : x.c.stop ≠ t + 1 := by
      have h1 := cond_false hc4 hc
      rw [hcond] at h1
      simpa using h1
    rw [hs] at hpc4
    exact .inl ⟨hpc4, ⟨by have := hd.lo; omega, by have := hd.hi; omega, hrc4, hrb4, hre4, hrsp4, hsv, hfr, henv,
      hfm, hdf⟩⟩

end

/-! ## The closure's entry and exit -/

/-- **What the entry's and the exit's walks need of a claim** (`CCtx.Ok`'s numbers, registers, stack and job's
words). -/
structure CCtx.WOk [Kraken.Labels] (x : CCtx) : Prop where
  lr : x.lr ≤ 63
  dvdHeld : 2 ^ x.lr ∣ x.held
  fh : x.firstRow + x.held < 2 ^ 64
  s32 : 32 ≤ x.S
  nw : ∀ r ∈ x.rs, NoWrap r.1 r.2
  lt : x.c.start < x.c.stop
  stop_le : x.c.stop ≤ x.held / 2 ^ x.lr
  rdi : reg x.m0 .rdi = x.env
  rsi : (reg x.m0 .rsi).toNat = x.c.start
  rdx : (reg x.m0 .rdx).toNat = x.c.stop
  stackOk : StackOk x.m0 x.S
  stackRs : ∀ p, scratchRet x.m0 x.S p → ¬ InRegions x.rs p
  env : x.Env x.m0.dmem
  df : x.m0.df = false

section
variable [Host] {x : CCtx}

/-- `CCtx.Ok` gives `CCtx.WOk`. -/
theorem CCtx.Ok.toW (h : x.Ok) : x.WOk :=
  ⟨h.lr, h.dvdHeld, h.fh, by have := h.ss; omega, h.nw, h.claim.1, h.claim.2.1, h.pre.1, h.pre.2.1, h.pre.2.2.1,
    h.stackOk, fun p hp hr ↦ h.stackJ p hp (.inl hr), (HoArgs.inv_iff.mp h.inv).1, h.df⟩

namespace CCtx.WOk
variable (h : x.WOk)
include h

theorem S_le : x.S ≤ (rspOf x.m0).toNat := h.stackOk.1
theorem rsp_lt : (rspOf x.m0).toNat + 8 ≤ 2 ^ 64 := h.stackOk.2.1

theorem F_toNat : x.F.toNat = (rspOf x.m0).toNat - 32 := by
  have := h.S_le
  have := h.s32
  unfold CCtx.F
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem stackBase_toNat : (rspOf x.m0 - BitVec.ofNat 64 x.S).toNat = (rspOf x.m0).toNat - x.S := by
  have := h.S_le
  have : x.S < 2 ^ 64 := by have := h.rsp_lt; omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  omega

theorem scratchRet_iff {p : BitVec 64} :
    scratchRet x.m0 x.S p ↔ (rspOf x.m0).toNat - x.S ≤ p.toNat ∧ p.toNat < (rspOf x.m0).toNat + 8 := by
  unfold scratchRet
  have := h.stackBase_toNat
  have := h.S_le
  have := h.rsp_lt
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
  omega

/-- The frame is on the claim's stack. -/
theorem frame_stack {i : Nat} (hi : i < 40) : scratchRet x.m0 x.S (x.F + BitVec.ofNat 64 i) := by
  have := h.F_toNat; have := h.rsp_lt; have := h.S_le; have := h.s32
  rw [h.scratchRet_iff, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The claim's stack is data memory at its entry. -/
theorem stack_mapped {p : BitVec 64} (hp : scratchRet x.m0 x.S p) : (x.m0.dmem.get? p).isSome := by
  obtain ⟨e, hi⟩ := inRange_base hp
  rw [← e]
  exact h.stackOk.2.2 _ hi

/-- **The loop's walks' hypotheses**, for any frame's bytes `mf`. -/
theorem loop (mf : DataMem) : (x.loopCtx mf).WOk where
  lr := h.lr
  dvdHeld := h.dvdHeld
  fh := h.fh
  nw := h.nw
  stop_le := h.stop_le
  fsz8 := (by decide : 8 ≤ 40)
  frNw := by
    show x.F.toNat + 40 ≤ 2 ^ 64
    have := h.F_toNat; have := h.rsp_lt; have := h.S_le; have := h.s32; omega
  frRs := fun i hi hr ↦ h.stackRs _ (h.frame_stack hi) hr

/-- **The entry's environment is well formed.** -/
theorem entryEnv_wf : x.entryEnv.WFRo := by
  have hF := (h.loop x.m0.dmem).frNw
  have hmem : (x.env, 8) ∈ x.rs := List.mem_cons_self
  refine Env.wf_of_ro ⟨⟨fun i hi ↦ h.stack_mapped (h.frame_stack hi), by unfold NoWrap; exact hF⟩,
    ⟨fun _ hi ↦ h.env.rs_mapped ⟨_, hmem, inRange_add' hi⟩, h.nw _ hmem⟩, trivial⟩ ?_
  intro r r' b b' n n' hr hne h1 h2
  change [(x.F, 40), (x.env, 8)][r]? = some (b, n) at h1
  change [(x.F, 40), (x.env, 8)][r']? = some (b', n') at h2
  change r ∉ [1] at hr
  have hr2 := (List.getElem?_eq_some_iff.mp h1).1
  have hr2' := (List.getElem?_eq_some_iff.mp h2).1
  simp only [List.mem_singleton, List.length_cons, List.length_nil] at hr hr2 hr2'
  obtain rfl : r = 0 := by omega
  obtain rfl : r' = 1 := by omega
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨rfl, rfl⟩ := h2
  exact apart_of_ne hF (by decide) (by decide) fun i hi j hj he ↦
    h.stackRs _ (h.frame_stack hi) ⟨(x.env, 8), hmem, he ▸ inRange_add' hj⟩

/-- **The entry's machine is `entryS`'s.** -/
theorem match_entry : Match x.entryEnv entryS x.m0 :=
  match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨CCtx.Ok.F_add32.symm, by
    show reg x.m0 .rdi = x.env + BitVec.ofInt 64 0
    rw [h.rdi]; exact (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial

end CCtx.WOk

variable {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

/-- **The entry**: the pushes, to the head of the claim's first task, the loop's frame's bytes from `8` those
after the pushes. Only the frame's first 32 bytes change (not the closure's return address). -/
theorem entryW (h : x.WOk) (hp : Placed code k)
    (hlift : ∀ s P, step1Acc x.y.ORd x.y.OWr Host.exe s P → tr s P) :
    Eventually tr (fun st ↦ st.pc = Host.addrOf (k + site.head) ∧ x.Pushed st.data.dmem ∧
      SameOutside x.m0.dmem st.data.dmem (InRange x.F 32) ∧ Kept x.m0.dmem st.data.dmem ∧
      LoopAt (x.loopCtx st.data.dmem) x.c.start x.c.start st.data) ⟨x.m0, Host.addrOf (k + 0)⟩ := by
  have hwf := h.entryEnv_wf
  have hm := h.match_entry
  obtain ⟨hrbx, hr14, hr15, hrsp, hrbp, hr12, hr13, hmem⟩ := entry_ok
  have hs : (reg x.m0 .rsi).toNat = x.c.start := h.rsi
  have he : (reg x.m0 .rdx).toNat = x.c.stop := h.rdx
  have hlt := h.lt
  have hFt := h.F_toNat; have := h.S_le; have := h.s32; have := h.rsp_lt
  have hmemE : (x.env, 8) ∈ x.rs := List.mem_cons_self
  refine Cfg.walk_thenR hlift hp wEntry hwf ⟨trivial, trivial, trivial⟩ (fun r b n hb i hi ↦ ?_)
    (fun r b n hb hr i hi ↦ ?_) rfl hm ⟨fun st1 ⟨_, hc1, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  · change [(x.F, 40), (x.env, 8)][r]? = some (b, n) at hb
    match r, hb with
    | 0, hb =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl (inRange_add' hi)
    | 1, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr ⟨_, hmemE, inRange_add' hi⟩
    | _ + 2, hb => simp at hb
  · change [(x.F, 40), (x.env, 8)][r]? = some (b, n) at hb
    change r ∉ [1] at hr
    match r, hb, hr with
    | 0, hb, _ =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact inRange_add' hi
    | 1, _, hr => exact absurd (List.mem_singleton_self 1) hr
    | _ + 2, hb, _ => simp at hb
  · -- No task: none, the claim is not empty.
    exfalso
    have := hc1.1
    change (!CmpOp.apply .ult .W64 (reg x.m0 .rsi) (reg x.m0 .rdx)) = true at this
    simp only [CmpOp.apply, low_W64, BitVec.ult, hs, he, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this hlt
  · -- The first task's head.
    have hl := h.loop st1.data.dmem
    have hsame : SameOutside x.m0.dmem st1.data.dmem (InRange x.F 32) := fun p hp' ↦
      hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp' (by
        rw [hmem] at hw
        have hw0 : w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 32 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> decide
        rw [hw0.1] at hb
        change [(x.F, 40), (x.env, 8)][0]? = some (b, sz) at hb
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        change x.F.toNat + w.off ≤ p.toNat at h1
        change p.toNat < x.F.toNat + w.off + w.n at h2
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
        omega)
    have hk1 : Kept x.m0.dmem st1.data.dmem := hm1.kept_ro hwf
    have hreg : ∀ r, wEntry.S1.reg r = some (.reg r) → reg st1.data r = reg x.m0 r := fun r hr ↦ hm1.regs _ _ hr
    have hw : ∀ o (r : Reg64), o + 8 ≤ 40 → firstOverlap 0 o 8 wEntry.S1.mem = some ⟨0, o, 8, .reg r⟩ →
        KeccakF.WordAt st1.data.dmem (x.F + BitVec.ofNat 64 o) (reg x.m0 r) := fun o r ho hf ↦
      KeccakF.wordAt_write hm1 (r := 0) (b := x.F) (sz := 40) rfl ho hf
    have hpush : x.Pushed st1.data.dmem := ⟨hw 8 .rbx (by decide) (by rw [hmem]; rfl),
      hw 16 .r14 (by decide) (by rw [hmem]; rfl), hw 24 .r15 (by decide) (by rw [hmem]; rfl)⟩
    have hrs : ∀ p, InRegions x.rs p → st1.data.dmem.get? p = x.m0.dmem.get? p := fun p hp' ↦
      hsame p fun hin ↦ by
        obtain ⟨e, hi⟩ := inRange_base hin
        exact h.stackRs _ (h.frame_stack (Nat.lt_trans hi (by decide))) (by rw [e]; exact hp')
    refine .done _ ⟨hpc1, hpush, hsame, hk1, ⟨Nat.le_refl _, hlt, ?_, ?_, ?_, (hm1.regs _ _ hrsp).trans rfl,
      fun r hr ↦ ?_, fun _ _ _ ↦ rfl, h.env.of_agree hrs, fun i hi ↦ hk1 _ (h.stack_mapped (h.frame_stack hi)),
      hm1.df.trans h.df⟩⟩
    · refine (hm1.regs _ _ hr14).trans ?_; show reg x.m0 .rsi = _; rw [← hs, ofNat_toNat']
    · refine (hm1.regs _ _ hrbx).trans ?_; show reg x.m0 .rdx = BitVec.ofNat 64 x.c.stop; rw [← he, ofNat_toNat']
    · refine (hm1.regs _ _ hr15).trans ?_
      show x.entryEnv.load 1 0 8 = x.e
      rw [load_usize (by rw [add_ofNat_zero]; exact h.env.1.1), ofNat_toNat']
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hreg _ hrbp
      · exact hreg _ hr12
      · exact hreg _ hr13

/-- **The exit**: the pops and the closure's return, from the loop's exit with the frame's bytes from `8` those
of `mf` (the pushes, the closure's return address). No byte changes. -/
theorem exitWR (h : x.WOk) (hp : Placed code k)
    (hlift : ∀ s P, step1Acc x.y.ORd x.y.OWr Host.exe s P → tr s P) {mf : DataMem} (hpush : x.Pushed mf)
    (hret : ∀ j < 8, mf.get? (rspOf x.m0 + BitVec.ofNat 64 j) = x.m0.dmem.get? (rspOf x.m0 + BitVec.ofNat 64 j))
    {t : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 64))
    (hd : LoopAt (x.loopCtx mf) t (t + 1) st.data) :
    Eventually tr (fun st' ↦ st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = x.m0.regs.get64 r) ∧ st'.data.df = false ∧
      st'.data.dmem = st.data.dmem) st := by
  have hl := h.loop mf
  have hFn := hl.frNw
  have hrsp := h.rsp_lt; have hS := h.S_le; have hFt := h.F_toNat; have := h.s32
  have hfr : ∀ i, 8 ≤ i → i < 40 → st.data.dmem.get? (x.F + BitVec.ofNat 64 i) = mf.get? (x.F + BitVec.ofNat 64 i) :=
    hd.frame
  have hwf : ((x.loopCtx mf).retEnv st.data).WF :=
    Env.wf_of ⟨⟨hd.frMapped, by unfold NoWrap; exact hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match ((x.loopCtx mf).retEnv st.data) site.retS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf st.data = x.F + BitVec.ofInt 64 8
      exact hd.rsp, trivial⟩ trivial trivial trivial
  have hpush' : x.Pushed st.data.dmem := pushed_of hpush fun i h1 h2 ↦ hfr i h1 (by omega)
  have hload : ∀ o v, KeccakF.WordAt st.data.dmem (x.F + BitVec.ofNat 64 o) v →
      ((x.loopCtx mf).retEnv st.data).load 0 o 8 = v := fun o v hv ↦ KeccakF.load_of_wordAt hv
  obtain ⟨hrbx, hr14, hr15, hrsp4, hrbp, hr12, hr13, hmem⟩ := exit_ok
  refine Cfg.walk_thenR hlift hp wExit hwf.toWFRo ⟨trivial, trivial⟩
    (fun r b n hb i hi ↦ .inl (frame_owr hb hi)) (fun r b n hb _ i hi ↦ frame_owr hb hi) hpc hm
    ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ .done _ ?_, trivial⟩
  have hd4 : st4.data.dmem = st.data.dmem := hm4.dmem_eq hwf hmem
  refine ⟨?_, ?_, fun r hr ↦ ?_, hm4.df.trans hd.df, hd4⟩
  · rw [hpc4]
    show Int64.ofBitVec (((x.loopCtx mf).retEnv st.data).load 0 32 8) = _
    refine ret_load (by
      rw [show ((x.loopCtx mf).retEnv st.data).base 0 = x.F from rfl, ← CCtx.Ok.F_add32]; rfl)
      (fun j hj ↦ ?_) fun j hj ↦ ?_
    · have hti : rspOf x.m0 + BitVec.ofNat 64 j = x.F + BitVec.ofNat 64 (32 + j) := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
        omega
      show st.data.dmem.get? _ = _
      rw [hti, hfr (32 + j) (by omega) (by omega), ← hti]
      exact hret j hj
    · have : scratchRet x.m0 x.S (rspOf x.m0 + BitVec.ofNat 64 j) := by
        rw [h.scratchRet_iff, toNat_add_ofNat _ _ (by omega)]; omega
      exact h.stack_mapped this
  · show st4.data.regs.get64 .rsp = _
    rw [hm4.regs _ _ hrsp4]
    show x.F + BitVec.ofInt 64 40 = _
    rw [← CCtx.Ok.F_add32, BitVec.add_assoc]; rfl
  · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · rw [hm4.regs _ _ hrbx]; exact hload 8 _ hpush'.1
    · rw [hm4.regs _ _ hrbp]; exact hd.saved .rbp (by simp)
    · rw [hm4.regs _ _ hr12]; exact hd.saved .r12 (by simp)
    · rw [hm4.regs _ _ hr13]; exact hd.saved .r13 (by simp)
    · rw [hm4.regs _ _ hr14]; exact hload 16 _ hpush'.2.1
    · rw [hm4.regs _ _ hr15]; exact hload 24 _ hpush'.2.2

/-- `exitWR` with mapped memory kept from the claim's entry. -/
theorem exitW (h : x.WOk) (hp : Placed code k)
    (hlift : ∀ s P, step1Acc x.y.ORd x.y.OWr Host.exe s P → tr s P) {mf : DataMem} (hpush : x.Pushed mf)
    (hret : ∀ j < 8, mf.get? (rspOf x.m0 + BitVec.ofNat 64 j) = x.m0.dmem.get? (rspOf x.m0 + BitVec.ofNat 64 j))
    {t : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 64))
    (hd : LoopAt (x.loopCtx mf) t (t + 1) st.data) (hk : Kept x.m0.dmem st.data.dmem) :
    Eventually tr (fun st' ↦ st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧
      Saved x.m0 st'.data ∧ st'.data.df = false ∧ st'.data.dmem = st.data.dmem) st :=
  (exitWR h hp hlift hpush hret hpc hd).monoR fun _ ⟨h1, h2, h3, h4, h5⟩ ↦
    ⟨h1, h2, ⟨h3, by rw [h5]; exact hk⟩, h4, h5⟩

end

end

end ProverX64V3Clmul.Ntt.HandOver
