module

public import ProverX64V3Clmul.Ntt.HandOver.Env
public import ProverX64V3Clmul.Calib.Run
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.Cfg.Div

/-!
# `hand_over`'s task loop: the loop's own code between two calls of the sink

These lemmas are for any step relation `tr` that takes each step within `Rd` and `Wr`. So they hold for a claim alone
(`step1`) and for a claim of the pool (`RunStepIn`). They ask of the job only its numbers (`Num`) and its words
(`Words`).

- `to_sink`: from the head of task `t` to the entry of the sink's call (`AtCall`), or to a stop: the chunk's test, the
  division, the walk to the call.
- `AtCall.regs`: the registers and the memory at that entry (`AtSink`).
- `ret_walk`: from the sink's return to the next task's head, or after the last task to the loop's exit.
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters

public section

/-! ## Arithmetic and conditions -/

/-- A leaf's one condition, true: `c` taken, or `c.not` not. -/
theorem cond_true [Kraken.Labels] {env : Env} {c : SBool} {cs : List (SBool × Bool)} (hc : CondsOk env cs)
    (h : (cs == [(c, true)]) = true ∨ (cs == [(c.not, false)]) = true) : c.eval env = true := by
  simp only [beq_iff_eq] at h
  rcases h with rfl | rfl
  · exact hc.1
  · have h1 : c.not.eval env = false := hc.1
    simpa [SBool.eval] using h1

/-- A leaf's one condition, false: `c` not taken, or `c.not` taken. -/
theorem cond_false [Kraken.Labels] {env : Env} {c : SBool} {cs : List (SBool × Bool)} (hc : CondsOk env cs)
    (h : (cs == [(c, false)]) = true ∨ (cs == [(c.not, true)]) = true) : c.eval env = false := by
  simp only [beq_iff_eq] at h
  rcases h with rfl | rfl
  · exact hc.1
  · have h1 : c.not.eval env = true := hc.1
    simpa [SBool.eval] using h1

theorem add_ofNat (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

theorem mul_ofNat (a b : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, Nat.mul_mod]

theorem shiftCount_ofNat {c : Nat} (hc : c ≤ 63) : shiftCount .W64 (BitVec.ofNat 64 c) = c := by
  unfold shiftCount shiftMask
  rw [toNat_low, BitVec.toNat_ofNat]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  show c &&& (2 ^ 6 - 1) = c
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

theorem shl_ofNat (a : Nat) {c : Nat} (hc : c ≤ 63) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 c) = BitVec.ofNat 64 (a * 2 ^ c) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_ofNat hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem sub_ofNat {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]
  simp only [Width.bits]
  omega

theorem eval_zext8' [Kraken.Labels] {env : Env} {r o v : Nat} (h : env.load r o 1 = BitVec.ofNat 64 v) (hv : v < 256) :
    (Sym.un (.zext .W8) .W32 (.load r o 1)).eval env = BitVec.ofNat 64 v := by
  simp only [Sym.eval, h, UnOp.apply]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, BitVec.toNat_setWidth, toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

theorem nS_eval [Kraken.Labels] {env : Env} {q : Nat} (h0 : env.vars 0 = BitVec.ofNat 64 q)
    (h1 : env.vars 1 = BitVec.ofNat 64 0) : nS.eval env = BitVec.ofNat 64 q := by
  show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (env.vars 0) (BitVec.ofNat 64 18446744073709551615))
    (if (SBool.cmp .ult .W64 (.var 1) (.lit 1)).eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  have hc : (SBool.cmp .ult .W64 (.var 1) (.lit 1)).eval env = true := by
    show CmpOp.apply .ult .W64 (env.vars 1) (BitVec.ofNat 64 1) = true
    rw [h1]; decide
  rw [hc, h0]
  simp only [↓reduceIte, BinOp.apply, low_W64, ext_W64]
  have e : ∀ y : BitVec 64, y - BitVec.ofNat 64 18446744073709551615 - BitVec.ofNat 64 1 = y := by
    intro y; bv_omega
  exact e _

/-- The return address at `a`, read as the environment's load. -/
theorem ret_load [Kraken.Labels] {env : Env} {r o : Nat} {m : MachineData}
    (ha : env.base r + BitVec.ofNat 64 o = rspOf m)
    (hget : ∀ j < 8, env.mem0.get? (rspOf m + BitVec.ofNat 64 j) = m.dmem.get? (rspOf m + BitVec.ofNat 64 j))
    (hmap : Mapped m.dmem (rspOf m) 8) :
    Int64.ofBitVec (env.load r o 8) = retOf m := by
  have hget' : ∀ j < 8, m.dmem.get? (rspOf m + BitVec.ofNat 64 j) =
      some ((m.dmem.get? (rspOf m + BitVec.ofNat 64 j)).getD 0) := fun j hj ↦ by
    have := hmap j hj
    revert this
    cases m.dmem.get? (rspOf m + BitVec.ofNat 64 j) <;> simp
  rw [retOf, loadInt_of_get? _ _ 8 _ hget', Option.getD_some]
  unfold Env.load
  congr 3
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [← Sym.addr_add, ha, hget j hj]

/-! ## The job's numbers -/

/-- **The job's numbers**: the block's size divides the window's rows, and no number of the loop reaches `2 ^ 64`. -/
structure HoArgs.Num (x : HoArgs) : Prop where
  lr : x.lr ≤ 63
  dvd : 2 ^ x.lr ∣ x.held
  fh : x.firstRow + x.held < 2 ^ 64
  len : x.len < 2 ^ 64
  chunk : x.chunk < 2 ^ 64

namespace HoArgs.Num
variable {x : HoArgs} (h : x.Num)
include h

theorem len_eq : x.len = x.held / 2 ^ x.lr * x.chunk := by
  obtain ⟨q, hq⟩ := h.dvd
  rw [HoArgs.len, HoArgs.chunk, hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  rw [Nat.mul_comm (2 ^ x.lr) q, Nat.mul_assoc, Nat.mul_comm (2 ^ x.lr) x.numNtts]

theorem mul_lt_held {t : Nat} (ht : t < x.held / 2 ^ x.lr) : t * 2 ^ x.lr < x.held := by
  obtain ⟨q, hq⟩ := h.dvd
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

end HoArgs.Num

section
variable [Host] {x : Ctx}

/-- The numbers of a claim alone. -/
theorem Ctx.Ok.num (h : x.Ok) : x.Num :=
  ⟨h.lr, h.dvdHeld, h.fh, h.inv.1.2.2.2.2.2.2.1, h.inv.1.2.2.2.2.2.1.1⟩

end

/-! ## From the head to the sink's call -/

section
variable [Host] {x : Ctx} {code : List Directive} {k t : Nat} {d : MachineData}
  {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- **The entry of the sink's call** for the task at the head `d`: a leaf of the division's walk with its checks. -/
def AtCall (x : Ctx) (k : Nat) (d : MachineData) (st : MachineState) : Prop :=
  ∃ S, x.L.callOk S = true ∧ Match (x.headEnv k d) S st.data ∧
    Stop.Ok (x.headEnv k d) k st (.callAt (.load 7 0 8) x.L.ret)

/-- The bytes that the loop's own code reads and writes: its frame and the job's words, and its frame. -/
structure Ctx.Own (x : Ctx) (Rd Wr : BitVec 64 → Prop) : Prop where
  rd : ∀ q ∈ x.regionsH, ∀ i < q.2, Rd (q.1 + BitVec.ofNat 64 i)
  wr : ∀ i < x.L.fsz, Wr (x.F + BitVec.ofNat 64 i)

/-- A walk under `tr`, its leaves by a property (`walk_cases`). -/
theorem walk_casesR (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) {jt : List (Nat × Nat)} {cuts : List Nat}
    {env : Env} (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv)
    (hwf : env.WFRo) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n, Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → r ∉ env.roRegions →
      ∀ i < n, Wr (b + BitVec.ofNat 64 i))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.thenR hlift (run_reachesAcc hp hw hwf hret hm hRd hWr) fun st ⟨lf, hlf, h⟩ ↦ cont lf hlf st h

theorem Ctx.Own.rdH (ho : x.Own Rd Wr) (r : Nat) (b : BitVec 64) (n : Nat)
    (hb : (x.headEnv k d).regions[r]? = some (b, n)) : ∀ i < n, Rd (b + BitVec.ofNat 64 i) :=
  ho.rd (b, n) (List.mem_of_getElem? (show x.regionsH[r]? = some (b, n) from hb))

theorem Ctx.Own.wrH (ho : x.Own Rd Wr) (r : Nat) (b : BitVec 64) (n : Nat)
    (hb : (x.headEnv k d).regions[r]? = some (b, n)) (hr : r ∉ (x.headEnv k d).roRegions) :
    ∀ i < n, Wr (b + BitVec.ofNat 64 i) := by
  change x.regionsH[r]? = some (b, n) at hb
  change r ∉ [1, 2, 3, 4, 5, 6, 7] at hr
  have hl : x.regionsH.length = 8 := rfl
  have hr8 := (List.getElem?_eq_some_iff.mp hb).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain rfl : r = 0 := by omega
  rw [regionsH_eq, List.getElem?_cons_zero, Option.some.injEq] at hb
  cases hb
  exact ho.wr

omit [Host] in
/-- The frame alone as an environment's regions. -/
theorem Ctx.Own.rdF (ho : x.Own Rd Wr) (r : Nat) (b : BitVec 64) (n : Nat)
    (hb : [(x.F, x.L.fsz)][r]? = some (b, n)) : ∀ i < n, Rd (b + BitVec.ofNat 64 i) := by
  have e := List.mem_singleton.mp (List.mem_of_getElem? hb)
  cases e
  exact ho.rd (x.F, x.L.fsz) (by rw [regionsH_eq]; exact List.mem_cons_self)

omit [Host] in
theorem Ctx.Own.wrF (ho : x.Own Rd Wr) (r : Nat) (b : BitVec 64) (n : Nat)
    (hb : [(x.F, x.L.fsz)][r]? = some (b, n)) : ∀ i < n, Wr (b + BitVec.ofNat 64 i) := by
  have e := List.mem_singleton.mp (List.mem_of_getElem? hb)
  cases e
  exact ho.wr

/-- The chunk's test. -/
theorem zeroC_eval (hn : x.Num) (hw : x.Words d.dmem) : zeroC.eval (x.headEnv k d) = decide (x.chunk = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((x.headEnv k d).load 2 8 8) ((x.headEnv k d).load 2 8 8))
    (BitVec.ofNat 64 0) = _
  rw [(x.loads (k := k) hn.lr hw).2.2.2.1]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  exact ProverX64V3Clmul.Calib.eq_ofNat hn.chunk (by decide)

/-- The 32-bit division's test: the window's words and the chunk below `2^32`. -/
theorem smallC_eval (hn : x.Num) (hw : x.Words d.dmem) (hs : smallC.eval (x.headEnv k d) = true) :
    x.len < 2 ^ 32 ∧ x.chunk < 2 ^ 32 := by
  obtain ⟨-, -, -, lc, ll, -⟩ := x.loads (k := k) hn.lr hw
  change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64
    ((x.headEnv k d).load 2 16 8) ((x.headEnv k d).load 2 8 8)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true at hs
  rw [lc, ll] at hs
  have hsh : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, hsh, beq_iff_eq] at hs
  have := congrArg BitVec.toNat hs
  have hl := hn.len
  have hc := hn.chunk
  change ((BitVec.ofNat 64 x.len ||| BitVec.ofNat 64 x.chunk) >>> 32).toNat = (0#64).toNat at this
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hl, Nat.shiftRight_eq_div_pow] at this
  have h1 : x.len ≤ x.len ||| x.chunk := Nat.left_le_or
  have h2 : x.chunk ≤ x.len ||| x.chunk := by rw [Nat.or_comm]; exact Nat.left_le_or
  simp at this
  omega

/-- The task is one of the chunks: the division's count of them is past it. -/
theorem inC_eval (hn : x.Num) (ht : t < x.held / 2 ^ x.lr) (hrc : reg d x.L.cR = BitVec.ofNat 64 t)
    (hc0 : x.chunk ≠ 0) : x.L.inC.eval (x.headEnv k d) = true := by
  have hq : (x.headEnv k d).vars 0 = BitVec.ofNat 64 (x.held / 2 ^ x.lr) := by
    show x.divVars 0 = _; simp only [Ctx.divVars, ↓reduceIte, hn.div_eq hc0]
  have hr : (x.headEnv k d).vars 1 = BitVec.ofNat 64 0 := by
    show x.divVars 1 = _; simp only [Ctx.divVars, Nat.one_ne_zero, ↓reduceIte, hn.mod_eq]
  have h3 := Nat.div_le_self x.held (2 ^ x.lr); have h4 := hn.fh
  show CmpOp.apply .ult .W64 ((x.headEnv k d).regs x.L.cR) (nS.eval (x.headEnv k d)) = true
  rw [nS_eval hq hr, show (x.headEnv k d).regs x.L.cR = BitVec.ofNat 64 t from hrc,
    ProverX64V3Clmul.Calib.ult_ofNat (by omega) (by omega)]
  simp only [decide_eq_true_eq]
  omega

/-- **From the division on**: the walk to the sink's call (`divOk`). -/
theorem after_div (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) (C : HoCode code x.L) (hp : Placed code k)
    (ho : x.Own Rd Wr) (hn : x.Num) (hwf : (x.headEnv k d).WFRo) (ht : t < x.held / 2 ^ x.lr)
    (hrc : reg d x.L.cR = BitVec.ofNat 64 t) (hc0 : x.chunk ≠ 0) {i : Nat} {lv : List Leaf} {S0 : SState}
    (hw : run code C.jt C.cuts i S0 = some lv) (hok : x.L.divOk lv = true) {st : MachineState}
    (hm : Match (x.headEnv k d) S0 st.data) (hpc : st.pc = Host.addrOf (k + i)) :
    Eventually tr (AtCall x k d) st := by
  have hlv : ∀ lf ∈ lv, lf.stop = .callAt (.load 7 0 8) x.L.ret ∧
      ((x.L.inLeaf lf.conds = true ∧ x.L.callOk lf.S = true) ∨ x.L.outLeaf lf.conds = true) := fun lf hlf ↦ by
    have := List.all_eq_true.mp hok lf hlf
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
    exact this
  refine walk_casesR hlift hp hw hwf (fun lf hlf ↦ by rw [(hlv lf hlf).1]; rfl) ho.rdH ho.wrH hpc hm
    fun lf hlf st' ⟨hm', hc', hpc'⟩ ↦ ?_
  obtain ⟨hs, hk | hk⟩ := hlv lf hlf
  · rw [hs] at hpc'
    exact .done _ ⟨lf.S, hk.2, hm', hpc'⟩
  · have h1 : x.L.inC.eval (x.headEnv k d) = false := by
      unfold HoSite.outLeaf at hk
      simp only [Bool.or_eq_true] at hk
      exact cond_false hc' hk
    rw [inC_eval hn ht hrc hc0] at h1
    cases h1

/-- **From the head of task `t` to the sink's call**, or to a stop. -/
theorem to_sink (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) (C : HoCode code x.L) (hp : Placed code k)
    (ho : x.Own Rd Wr) (hn : x.Num) (hF : x.F.toNat + x.L.fsz ≤ 2 ^ 64) {st : MachineState}
    (hfm : Mapped st.data.dmem x.F x.L.fsz) (hw : x.Words st.data.dmem) (hwf : (x.headEnv k st.data).WFRo)
    (ht : t < x.held / 2 ^ x.lr) (hrc : reg st.data x.L.cR = BitVec.ofNat 64 t)
    (hrsp : reg st.data .rsp = x.F + 8#64) (hre : reg st.data x.L.eR = x.e)
    (hpc : st.pc = Host.addrOf (k + x.L.head)) :
    Eventually tr (fun st' ↦ x.chunk = 0 ∧ AtStop st' ∨ x.chunk ≠ 0 ∧ AtCall x k st.data st') st := by
  have hm := x.match_headS (k := k) hn.lr hw hrsp hre
  obtain ⟨-, -, -, lc, ll, -⟩ := x.loads (k := k) hn.lr hw
  have hz := zeroC_eval (k := k) hn hw
  have hokH := C.okH
  simp only [headOk, Bool.and_eq_true, beq_iff_eq] at hokH
  obtain ⟨⟨⟨⟨⟨⟨hrspP, hax32⟩, hr832⟩, hdx32⟩, hax64⟩, hr864⟩, hdx64⟩ := hokH
  refine Cfg.walk_thenR hlift hp C.wH hwf ⟨trivial, trivial, trivial, trivial⟩ ho.rdH ho.wrH hpc hm
    ⟨?_, ?_, ?_, trivial⟩
  · -- The chunk `0`: the panic.
    intro st1 ⟨hm1, hc1, hpc1⟩
    have hc0 : x.chunk = 0 := by
      have h1 : zeroC.eval (x.headEnv k st.data) = true := hc1.1
      rw [hz] at h1; simpa using h1
    have hwf4 : (x.stEnv k st1.data).WF :=
      Env.wf_of ⟨⟨fun i hi ↦ hm1.kept_ro hwf _ (hfm i hi), by unfold NoWrap; omega⟩, trivial⟩
        (List.pairwise_singleton _ _)
    have hm4 : Match (x.stEnv k st1.data) x.L.retS st1.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hm1.regs _ _ hrspP).trans rfl, trivial⟩ trivial trivial trivial
    refine walk_casesR hlift hp C.wP hwf4.toWFRo (fun lf hlf ↦ ?_) ho.rdF (fun r b n hb _ ↦ ho.wrF r b n hb) hpc1 hm4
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
        exact .done _ (.inl ⟨hc0, l, this.1, hpc'.1⟩)
      | _ => intro _ this; cases this
  · -- The 32-bit division.
    intro ⟨m1, pc1⟩ ⟨hm1, hc1, hpc1⟩
    change pc1 = _ at hpc1
    subst hpc1
    have hs := smallC_eval (k := k) hn hw hc1.1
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
    refine Eventually.thenR hlift (step_divAcc (i := 0) (j := 1) (Or.inl rfl)
      (NativeRustcX64.Sym.Cfg.placed_infix hp C.c32) hm1
      (by rw [hm1.regs _ _ hdx32]; rfl) (by
        rw [hr8]; intro h0; have := congrArg BitVec.toNat h0; rw [hlow _ hc32] at this; exact hc0 this)
      (by
        show x.divVars 0 = _
        simp only [Ctx.divVars, ↓reduceIte]
        rw [udivW, hax, hr8, hlowt, hlow _ hc32])
      (by
        show x.divVars 1 = _
        simp only [Ctx.divVars, Nat.one_ne_zero, ↓reduceIte]
        rw [umodW, hax, hr8, hlowt, hlow _ hc32])) fun st2 ⟨hpc2, hm2⟩ ↦ ?_
    exact (after_div hlift C hp ho hn hwf ht hrc hc0 C.w32 C.ok32 hm2 hpc2).monoR fun _ h ↦ .inr ⟨hc0, h⟩
  · -- The 64-bit division.
    intro ⟨m1, pc1⟩ ⟨hm1, hc1, hpc1⟩
    change pc1 = _ at hpc1
    subst hpc1
    have hc0 : x.chunk ≠ 0 := by
      have h1 : zeroC.eval (x.headEnv k st.data) = false := hc1.2.1
      rw [hz] at h1; simpa using h1
    have hr8 : m1.regs.get64 .r8 = BitVec.ofNat 64 x.chunk := (hm1.regs _ _ hr864).trans lc
    have hax : m1.regs.get64 .rax = BitVec.ofNat 64 x.len := (hm1.regs _ _ hax64).trans ll
    have hl := hn.len
    have hc := hn.chunk
    refine Eventually.thenR hlift (step_divAcc (i := 0) (j := 1) (Or.inr rfl)
      (NativeRustcX64.Sym.Cfg.placed_infix hp C.c64) hm1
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
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hc])) fun st2 ⟨hpc2, hm2⟩ ↦ ?_
    exact (after_div hlift C hp ho hn hwf ht hrc hc0 C.w64 C.ok64 hm2 hpc2).monoR fun _ h ↦ .inr ⟨hc0, h⟩

/-- **At the entry of the sink's call for task `t`**, from the head `d`: the call's registers, RSP the frame's base, the
loop's registers kept, and memory changed only in the return address's slot. -/
structure AtSink (x : Ctx) (t : Nat) (d m : MachineData) : Prop where
  rdi : reg m .rdi = x.s.data
  rsi : reg m .rsi = BitVec.ofNat 64 (x.first t)
  rdx : reg m .rdx = x.w + BitVec.ofNat 64 (8 * (t * (x.numNtts * 2 ^ x.lr)))
  rcx : reg m .rcx = BitVec.ofNat 64 x.chunk
  rsp : rspOf m = x.F
  regs : ∀ r ∈ [Reg64.rbp, .r12, .r13, x.L.bR], reg m r = reg d r
  rc : reg m x.L.cR = BitVec.ofNat 64 (t + x.L.inc.toNat)
  re : reg m x.L.eR = x.e
  same : SameOutside d.dmem m.dmem (InRange x.F 8)
  kept : Kept d.dmem m.dmem
  df : m.df = d.df

/-- **The registers and the memory at the sink's call.** -/
theorem AtCall.regs {st : MachineState} (hst : AtCall x k d st) (hn : x.Num) (h8 : 8 ≤ x.L.fsz)
    (hFn : x.F.toNat + x.L.fsz ≤ 2 ^ 64) (hw : x.Words d.dmem) (hwf : (x.headEnv k d).WFRo)
    (ht : t < x.held / 2 ^ x.lr) (hrc : reg d x.L.cR = BitVec.ofNat 64 t) :
    st.pc = x.s.entry ∧ retOf st.data = Host.addrOf (k + x.L.ret) ∧ AtSink x t d st.data := by
  obtain ⟨S, hS, hm, hpc⟩ := hst
  obtain ⟨-, -, lw, lc, ll, -, ldata, -, -, -, lfr, llr, lent⟩ := x.loads (k := k) hn.lr hw
  simp only [HoSite.callOk, Bool.and_eq_true, beq_iff_eq] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrdi, hrsi⟩, hrdx⟩, hrcx⟩, hrsp⟩, hrbp⟩, hr12⟩, hr13⟩, hrb⟩, hre⟩, hrcS⟩, hmem⟩ := hS
  obtain ⟨mc, pc⟩ := st
  change Match (x.headEnv k d) S mc at hm
  -- The task's numbers.
  have hlr := hn.lr
  have hcl := hn.chunk_le ht
  have hlen := hn.len
  have hch := hn.chunk
  have hchunk : x.chunk = x.numNtts * 2 ^ x.lr := rfl
  have hrcd : (x.headEnv k d).regs x.L.cR = BitVec.ofNat 64 t := hrc
  -- The call's registers.
  have ersi : reg mc .rsi = BitVec.ofNat 64 (x.first t) := (hm.regs _ _ hrsi).trans (by
    show BinOp.apply .add .W64 ((x.headEnv k d).load 5 0 8) (BinOp.apply .shl .W64 ((x.headEnv k d).regs x.L.cR)
      ((Sym.un (.zext .W8) .W32 (.load 6 0 1)).eval (x.headEnv k d))) = _
    rw [lfr, eval_zext8' llr (by omega), hrcd, shl_ofNat _ hlr, add_ofNat]
    rfl)
  have erdx : reg mc .rdx = x.w + BitVec.ofNat 64 (8 * (t * (x.numNtts * 2 ^ x.lr))) := (hm.regs _ _ hrdx).trans (by
    show BinOp.apply .add .W64 ((x.headEnv k d).load 2 0 8) (BinOp.apply .shl .W64
      (BinOp.apply .mul .W64 ((x.headEnv k d).load 2 8 8) ((x.headEnv k d).regs x.L.cR)) (BitVec.ofNat 64 3)) = _
    rw [lw, lc, hrcd, mul_ofNat, shl_ofNat _ (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 2
    rw [← hchunk]
    ring)
  have ercx : reg mc .rcx = BitVec.ofNat 64 x.chunk := (hm.regs _ _ hrcx).trans (by
    show (if (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg x.L.cR)))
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
    exact lc)
  have ersp : rspOf mc = x.F := (hm.regs _ _ hrsp).trans (BitVec.add_zero _)
  have erdi : reg mc .rdi = x.s.data := (hm.regs _ _ hrdi).trans ldata
  have ereg' : ∀ r ∈ [Reg64.rbp, .r12, .r13, x.L.bR], reg mc r = reg d r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hm.regs _ _ hrbp
    · exact hm.regs _ _ hr12
    · exact hm.regs _ _ hr13
    · exact hm.regs _ _ hrb
  have ec : reg mc x.L.cR = BitVec.ofNat 64 (t + x.L.inc.toNat) := (hm.regs _ _ hrcS).trans (by
    unfold HoSite.cCall
    cases x.L.inc
    · rw [Bool.toNat_false, Nat.add_zero]
      exact hrcd
    · show BinOp.apply .add .W64 ((x.headEnv k d).regs x.L.cR) (BitVec.ofNat 64 1) = _
      rw [hrcd, add_ofNat, Bool.toNat_true])
  have ee : reg mc x.L.eR = x.e := (hm.regs _ _ hre).trans (BitVec.add_zero _)
  -- The call's block writes only the return address's slot, at the frame's base.
  have hsame : SameOutside d.dmem mc.dmem (InRange x.F 8) := fun p hp' ↦
    hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp' (by
      rw [hmem, List.mem_singleton] at hw
      subst hw
      change x.regionsH[0]? = some (b, sz) at hb
      simp only [Ctx.regionsH, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
      simp only at h1 h2
      omega)
  have h1 : pc = Int64.ofBitVec ((x.headEnv k d).load 7 0 8) := hpc.1
  exact ⟨by show pc = _; rw [h1, lent, Int64.ofBitVec_toBitVec], hpc.2,
    ⟨erdi, ersi, erdx, ercx, ersp, ereg', ec, ee, hsame, hm.kept_ro hwf, hm.df⟩⟩

/-! ## After the sink's call -/

omit [Host] in
/-- The loop's registers are callee-saved. -/
theorem HoCode.saved' {L : HoSite} (C : HoCode code L) :
    calleeSaved L.cR = true ∧ calleeSaved L.bR = true ∧ calleeSaved L.eR = true := by
  have := C.okS
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at this
  exact ⟨this.1, this.2.1, this.2.2⟩

/-- **After the walk from the sink's return**: the next task `t` in its register, the loop's other registers
and the memory as they were, at the next task's head, or after the claim's last task at the loop's exit. -/
structure AfterSink (x : Ctx) (k t : Nat) (d : MachineData) (st : MachineState) : Prop where
  mem : st.data.dmem = d.dmem
  rsp : reg st.data .rsp = x.F + 8#64
  regs : ∀ r ∈ [Reg64.rbp, .r12, .r13, x.L.bR, x.L.eR], reg st.data r = reg d r
  rc : reg st.data x.L.cR = BitVec.ofNat 64 t
  df : st.data.df = d.df
  pc : x.c.stop = t ∧ st.pc = Host.addrOf (k + x.L.exit) ∨ x.c.stop ≠ t ∧ st.pc = Host.addrOf (k + x.L.head)

/-- **From the sink's return for task `t`** to the next task's head, or after the last task to the loop's exit. -/
theorem ret_walk (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) (C : HoCode code x.L) (hp : Placed code k)
    (ho : x.Own Rd Wr) (hF : x.F.toNat + x.L.fsz ≤ 2 ^ 64) {st : MachineState}
    (hfm : Mapped st.data.dmem x.F x.L.fsz) (hpc : st.pc = Host.addrOf (k + x.L.ret))
    (hrsp : rspOf st.data = x.F + 8#64) (hrb : reg st.data x.L.bR = BitVec.ofNat 64 x.c.stop)
    (hrc : reg st.data x.L.cR = BitVec.ofNat 64 (t + x.L.inc.toNat)) (hstop : x.c.stop < 2 ^ 64)
    (ht : t + 1 < 2 ^ 64) : Eventually tr (AfterSink x k (t + 1) st.data) st := by
  have hwf : (x.retEnv st.data).WF :=
    Env.wf_of ⟨⟨hfm, by unfold NoWrap; omega⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (x.retEnv st.data) x.L.retS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf st.data = x.F + BitVec.ofInt 64 8
      rw [hrsp]; rfl, trivial⟩ trivial trivial trivial
  have hca : x.L.cAfter.eval (x.retEnv st.data) = BitVec.ofNat 64 (t + 1) := by
    unfold HoSite.cAfter
    revert hrc
    cases x.L.inc
    · intro hrc
      show BinOp.apply .add .W64 (reg st.data x.L.cR) (BitVec.ofNat 64 1) = _
      rw [hrc, Bool.toNat_false, Nat.add_zero, add_ofNat]
    · intro hrc
      rw [Bool.toNat_true] at hrc
      exact hrc
  have hcond : x.L.lastC.eval (x.retEnv st.data) = decide (x.c.stop = t + 1) := by
    show CmpOp.apply .eq .W64 (reg st.data x.L.bR) (x.L.cAfter.eval (x.retEnv st.data)) = _
    rw [hrb, hca, ProverX64V3Clmul.Calib.eq_ofNat hstop ht]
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
  refine walk_casesR hlift hp C.wR hwf.toWFRo (fun lf hlf ↦ ?_) ho.rdF (fun r b n hb _ ↦ ho.wrF r b n hb) hpc hm
    fun lf hlf st4 ⟨hm4, hc4, hpc4⟩ ↦ ?_
  · rcases (hok lf hlf).2.2.2.2 with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs] <;> trivial
  obtain ⟨hmem, hrsp4, hk, hcR, hcase⟩ := hok lf hlf
  refine .done _ ⟨hm4.dmem_eq hwf hmem, (hm4.regs _ _ hrsp4).trans rfl, fun r hr ↦ hm4.regs _ _ (hk r hr),
    (hm4.regs _ _ hcR).trans hca, hm4.df, ?_⟩
  rcases hcase with ⟨hc, hs⟩ | ⟨hc, hs⟩
  · have h1 := cond_true hc4 hc
    rw [hcond] at h1
    rw [hs] at hpc4
    exact .inl ⟨by simpa using h1, hpc4⟩
  · have h1 := cond_false hc4 hc
    rw [hcond] at h1
    rw [hs] at hpc4
    exact .inr ⟨by simpa using h1, hpc4⟩

end

end

end ProverX64V3Clmul.Ntt.HandOver
