module

public import ProverAsm.Commit.X64.Rows.WholeFacts
import ProverAsm.Commit.X64.Absorb.Div
public import ProverX64V3Clmul.Ntt.GatheredRun.BlockCalls
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Rows.WholeCuts
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows

/-!
# `rows` of a codeword kept whole: the buffer and the loop's edges

From the entry, the size (`arg_step`), the one `malloc` (`siz_step`) and the head of the loop (`post_step`). `Loop i m`
is what the loop knows: `i` positions are counted, and the rows of `m` positions are in the buffer (`Filled`).
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.GatheredRun (mul_ev add_ev sub_ev)

set_option Elab.async false

@[expose] public section

/-! ## Values -/

section
variable [Host] {env : Env} {a b : Sym} {m n : Nat}

/-- A word of a region, from its `usize`. -/
theorem load_usize {r o v : Nat} {x : BitVec 64} (hb : env.base r = x) (h : UsizeAt env.mem0 (off x o) v) :
    (Sym.load r o 8).eval env = BitVec.ofNat 64 v :=
  ProverX64V3Clmul.Trace.eval_load (by rw [hb]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt h)

theorem ult_ev (ha : a.eval env = BitVec.ofNat 64 m) (hb : b.eval env = BitVec.ofNat 64 n) (hm : m < 2 ^ 64)
    (hn : n < 2 ^ 64) : (SBool.cmp .ult .W64 a b).eval env = decide (m < n) := by
  show (low .W64 (a.eval env)).ult (low .W64 (b.eval env)) = _
  rw [low_W64, low_W64, ha, hb]
  show decide ((BitVec.ofNat 64 m).toNat < (BitVec.ofNat 64 n).toNat) = _
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn]

theorem eq_ev (ha : a.eval env = BitVec.ofNat 64 m) (hb : b.eval env = BitVec.ofNat 64 n) (hm : m < 2 ^ 64)
    (hn : n < 2 ^ 64) : (SBool.cmp .eq .W64 a b).eval env = decide (m = n) := by
  rw [Bool.eq_iff_iff, ProverX64V3Clmul.Ntt.GatheredRun.eq_ev ha hb hm hn, decide_eq_true_eq]

/-- The test `ja` that a room of `n` bytes for `m` fails. -/
theorem not_above (ha : a.eval env = BitVec.ofNat 64 m) (hb : b.eval env = BitVec.ofNat 64 n) (hm : m < 2 ^ 64)
    (hn : n < 2 ^ 64) (h : m ≤ n)
    (hc : (SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval env = true) : False := by
  have hc' : (!(SBool.cmp .ult .W64 a b).eval env && !(SBool.cmp .eq .W64 a b).eval env) = true := hc
  rw [ult_ev ha hb hm hn, eq_ev ha hb hm hn] at hc'
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc'
  omega

end

/-! ## The state of the loop -/

section
variable [Host]

/-- Where byte `j` of the result is in the codeword: in the row of position `j / (8 n)`, at byte `j % (8 n)`. -/
def srcOf (ps : List Nat) (n j : Nat) : Nat := 8 * (ps.getD (j / (8 * n)) 0 * n) + j % (8 * n)

/-- The rows of the first `m` positions are in the buffer at `p`. -/
def Filled (m0 : MachineData) (w : BitVec 64) (ps : List Nat) (n : Nat) (p : BitVec 64) (m : Nat) (d : DataMem) :
    Prop :=
  ∀ j < 8 * (m * n), d.get? (p + BitVec.ofNat 64 j) = m0.dmem.get? (w + BitVec.ofNat 64 (srcOf ps n j))

/-- The buffer: one new live block of the vector's bytes, at ghost 24. -/
def Buf1 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (tot : Nat) (p : BitVec 64) (d : MachineData) : Prop :=
  p ≠ 0 ∧ p.toNat % 8 = 0 ∧ ∃ σ, RtOk rt σ0 m0 σ d ∧ σ.live = (p, 8 * tot) :: σ0.live ∧ NewBlk σ0 m0 σ d p (8 * tot)

/-- The ghosts that the loop does not change. -/
def fixL (n cnt len : Nat) (w : BitVec 64) : List (Nat × BitVec 64) :=
  [(22, BitVec.ofNat 64 n), (23, BitVec.ofNat 64 (n * cnt)), (25, w), (26, BitVec.ofNat 64 len)]

/-- **In the loop**: `i` positions counted, the rows of `m` positions in the buffer. -/
def Loop (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (n : Nat) (ps : List Nat) (len : Nat) (w : BitVec 64)
    (i m : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (∀ p ∈ fixL n ps.length len w, g p.1 = p.2) ∧ g 27 = BitVec.ofNat 64 (8 * ps.length) ∧
    g 28 = BitVec.ofNat 64 (8 * i) ∧ g 29 = BitVec.ofNat 64 (i * n) ∧ Buf1 rt σ0 m0 (n * ps.length) (g 24) d ∧
    Filled m0 w ps n (g 24) m d.dmem

/-- At the head of the loop, ghost 20 is the address of the position that the code reads. -/
def AtHead (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (n : Nat) (ps : List Nat) (len : Nat) (w : BitVec 64)
    (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Loop rt σ0 m0 n ps len w i i g d ∧ g 20 = off (reg m0 .r9) (8 * i)

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr N n : Nat} {σ0 : RtState} {ps : List Nat} {xs : List K}
  {w : BitVec 64} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-! ## The size -/

/-- The ghosts after the test of the size. -/
def fixS (n cnt : Nat) : List (Nat × BitVec 64) :=
  [(21, BitVec.ofNat 64 cnt), (22, BitVec.ofNat 64 n), (23, BitVec.ofNat 64 (n * cnt))]

omit [Host] in
/-- The words of a list that fits are less than `2 ^ 61`. -/
theorem size_shr [Host] {env : Env} {a : Sym} {s : Nat} (ha : a.eval env = BitVec.ofNat 64 s)
    (hs : 8 * s < 2 ^ 63) : (Sym.bin .shr .W64 a (.lit 61)).eval env = 0#64 := by
  show BinOp.apply .shr .W64 (a.eval env) (BitVec.ofNat 64 61) = 0#64
  refine BitVec.eq_of_toNat_eq ?_
  rw [ProverAsm.Commit.X64.Absorb.shr_apply_toNat _ (by decide), ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]
  rfl

omit [Host] in
/-- Its bytes are at most `2 ^ 63 - 8`. -/
theorem size_le [Host] {env : Env} {a : Sym} {s : Nat} (ha : a.eval env = BitVec.ofNat 64 s)
    (hs : 8 * s < 2 ^ 63) : (SBool.or (.cmp .ult .W64 (.bin .mul .W64 a (.lit 8)) (.lit 9223372036854775800))
      (.cmp .eq .W64 (.bin .mul .W64 a (.lit 8)) (.lit 9223372036854775800))).eval env = true := by
  have h2 : (Sym.bin .mul .W64 a (.lit 8)).eval env = BitVec.ofNat 64 (s * 8) := mul_ev ha rfl
  show (_ || _) = true
  rw [Bool.or_eq_true]
  rcases Nat.lt_or_ge (s * 8) 9223372036854775800 with hlt | hge
  · exact .inl ((ult_ev h2 rfl (by omega) (by decide)).trans (decide_eq_true hlt))
  · have he : s * 8 = 9223372036854775800 := by omega
    right
    show (low .W64 ((Sym.bin .mul .W64 a (.lit 8)).eval env) == low .W64 (BitVec.ofNat 64 9223372036854775800)) = true
    rw [h2, he]
    exact beq_self_eq_true _

omit [Host] in
/-- **The test of a list's size does not fail for a list that fits**: `s` words, `8 * s` bytes. -/
theorem size_fits [Host] {env : Env} {a : Sym} {s : Nat} (ha : a.eval env = BitVec.ofNat 64 s)
    (hs : 8 * s < 2 ^ 63)
    (h : (SBool.cmp .eq .W8 (.bin .and .W8
      (.bin .merge .W8 (.bin .shr .W64 a (.lit 61)) (.ite (.cmp .eq .W64 (.bin .shr .W64 a (.lit 61)) (.lit 0))
        (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.lit 9223372036854775800) (.ite (.or
        (.cmp .ult .W64 (.bin .mul .W64 a (.lit 8)) (.lit 9223372036854775800))
        (.cmp .eq .W64 (.bin .mul .W64 a (.lit 8)) (.lit 9223372036854775800))) (.lit 1) (.lit 0))))
      (.lit 0)).not.eval env = false) : False := by
  have h1 : (Sym.bin .shr .W64 a (.lit 61)).eval env = 0#64 := size_shr ha hs
  exact Bool.noConfusion ((show ∀ (x : BitVec 64) (b : Bool), x = 0#64 → b = true →
    (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8
      (BinOp.apply .merge .W8 x (if CmpOp.apply .eq .W64 x (BitVec.ofNat 64 0) then BitVec.ofNat 64 1
        else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 (BitVec.ofNat 64 9223372036854775800) (if b then BitVec.ofNat 64 1
        else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0))) = true by
      rintro _ _ rfl rfl; decide) _ _ h1 (size_le ha hs) |>.symm.trans h)

omit [Host] in
/-- `size_fits` for the test as the other arm has it. -/
theorem size_fits' [Host] {env : Env} {a : Sym} {s : Nat} (ha : a.eval env = BitVec.ofNat 64 s)
    (hs : 8 * s < 2 ^ 63)
    (h : (SBool.cmp .eq .W8 (.bin .or .W8
      (.bin .merge .W8 (.lit 9223372036854775800) (.ite (.and
        (SBool.not (.cmp .ult .W64 (.bin .mul .W64 a (.lit 8)) (.lit 9223372036854775800)))
        (SBool.not (.cmp .eq .W64 (.bin .mul .W64 a (.lit 8)) (.lit 9223372036854775800)))) (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.bin .shr .W64 a (.lit 61)) (.ite (SBool.not (.cmp .eq .W64 (.bin .shr .W64 a (.lit 61))
        (.lit 0))) (.lit 1) (.lit 0))))
      (.lit 0)).eval env = false) : False := by
  have h1 : (Sym.bin .shr .W64 a (.lit 61)).eval env = 0#64 := size_shr ha hs
  have h2 : (_ || _) = true := size_le ha hs
  have h3 : ∀ b c : Bool, (b || c) = true → (!b && !c) = false := by decide
  exact Bool.noConfusion ((show ∀ (x : BitVec 64) (b : Bool), x = 0#64 → b = false →
    (CmpOp.apply .eq .W8 (BinOp.apply .or .W8
      (BinOp.apply .merge .W8 (BitVec.ofNat 64 9223372036854775800) (if b then BitVec.ofNat 64 1
        else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 x (if !(CmpOp.apply .eq .W64 x (BitVec.ofNat 64 0)) then BitVec.ofNat 64 1
        else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0)) = true by
      rintro _ _ rfl rfl; decide) _ _ h1 (h3 _ _ h2) |>.symm.trans h)

sym_walk wArg := run code jtW cutsW arg.i arg.S

/-- **From the entry to the test of the size.** The dimension is the codeword's, and the tag is 0. -/
theorem arg_step (hp : Placed code k) (hW : Whole rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) :
    Eventually (step1 Host.exe) (fun st => AllocAbort st ∨ ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) siz
      (Allocd rt σ0 m0 [] [] (fixS n ps.length)) g st (rtRel σ0.own)) ⟨m0, Host.addrOf k⟩ := by
  have hC := hW.ctx hS
  have hA := arg_at (k := k) hW.toArmPre hS
  have hc : Std arg = true := by decide +kernel
  have h20 := gA_arg (k := k) hW.toArmPre hS
  have hstd := std_cut hW.toArmPre hS hA hc fun _ => by
    rw [h20]; exact ⟨hW.arg.1.1, fun i hi => hW.arg_mine hS hi⟩
  have b2 : (arg.envAt k (gA k m0) m0).base 2 = reg m0 .rsi := Env.base_eq (n := 48) (region_eq hA hc (by decide))
  have b3 : (arg.envAt k (gA k m0) m0).base 3 = reg m0 .rdx := Env.base_eq (n := 72) (region_eq hA hc (by decide))
  have b6 : (arg.envAt k (gA k m0) m0).base 6 = off (rspOf m0) 8 := by rw [← h20]; rfl
  have l0 : (Sym.load 3 0 8).eval (arg.envAt k (gA k m0) m0) = BitVec.ofNat 64 0 :=
    load_usize b3 (by rw [off, BitVec.add_zero]; exact hW.tag)
  have l8 : (Sym.load 3 8 8).eval (arg.envAt k (gA k m0) m0) = BitVec.ofNat 64 N := load_usize b3 hW.cwN
  have l40 : (Sym.load 2 40 8).eval (arg.envAt k (gA k m0) m0) = BitVec.ofNat 64 N := load_usize b2 hW.dim
  have l16 : (Sym.load 3 16 8).eval (arg.envAt k (gA k m0) m0) = BitVec.ofNat 64 n := load_usize b3 hW.cwn
  have l6 : (Sym.load 6 0 8).eval (arg.envAt k (gA k m0) m0) = BitVec.ofNat 64 ps.length :=
    ProverX64V3Clmul.Trace.eval_load (by rw [b6, BitVec.add_zero]; exact hW.cnt)
  refine At2.walk hp hA (cuts := cutsW) (jt := jtW) wArg ⟨trivial, trivial, rfl, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, fun st1 ⟨_, hc2, _⟩ => ?_, fun st1 ⟨_, hc1, _⟩ => ?_,
    trivial⟩
  · have h : (!(SBool.cmp .eq .W64 (.load 3 8 8) (.load 2 40 8)).eval (arg.envAt k (gA k m0) m0)) = true := hc1.1
    rw [eq_ev l8 l40 hW.cwN.1 hW.cwN.1] at h
    simp at h
  · have hB := allocd_next (B := siz) hC hA hstd (by decide +kernel) (by decide) hm hpc
      (σs := [(21, .load 6 0 8), (22, .load 3 16 8), (23, .bin .mul .W64 (.load 3 16 8) (.load 6 0 8))]) (p := 6)
      (lim := [(0, 0, 608)]) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) rfl
      (fun q hq => by cases hq) (by decide +kernel) (by decide +kernel)
    exact .done _ (.inr ⟨_, { hB with p := ⟨hB.p.1, hB.p.2.1, fun q hq => by
      simp only [fixS, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact l6
      · exact l16
      · exact mul_ev l16 l6, hB.p.2.2.2⟩ }⟩)
  · -- the size fits
    exact (size_fits (env := arg.envAt k (gA k m0) m0) (mul_ev l16 l6) hW.size hc2.1).elim
  · have := (zero_test (.load 3 0 8) hc1.1).mpr l0
    cases this

/-! ## The buffer -/

sym_walk wSiz := run code jtW cutsW siz.i siz.S

/-- **The one `malloc`**, of the vector's bytes. -/
theorem siz_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 608 ≤ S)
    (hW : Whole rt S σ0 N n ps xs w m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) siz (Allocd rt σ0 m0 [] [] (fixS n ps.length)) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) post
      (AllocdPost rt σ0 m0 [] [] ((21, BitVec.ofNat 64 ps.length) :: fixL n ps.length xs.length w) 24
        (8 * (n * ps.length))) g' st' (rtRel σ0.own)) st := by
  have hS : 608 ≤ S := by omega
  have hC := hW.ctx hS
  have hc : Std siz = true := by decide +kernel
  have hstd := std_cut hW.toArmPre hS hA hc fun h => absurd h (by decide)
  have f := hA.p.2.2.1
  have h21 : g 21 = BitVec.ofNat 64 ps.length := f (21, BitVec.ofNat 64 ps.length) (by simp [fixS])
  have h22 : g 22 = BitVec.ofNat 64 n := f (22, BitVec.ofNat 64 n) (by simp [fixS])
  have h23 : g 23 = BitVec.ofNat 64 (n * ps.length) := f (23, BitVec.ofNat 64 (n * ps.length)) (by simp [fixS])
  have hsz := hW.size
  have hpos : 0 < n * ps.length := Nat.mul_pos hW.n0 hW.ps0
  have hmul : (Sym.bin .mul .W64 (.var 23) (.lit 8)).eval (siz.envAt k g st.data) =
      BitVec.ofNat 64 (n * ps.length * 8) := mul_ev h23 rfl
  have hx : (BitVec.ofNat 64 (n * ps.length * 8)).toNat = 8 * (n * ps.length) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have b3 : (siz.envAt k g st.data).base 3 = reg m0 .rdx := Env.base_eq (n := 72) (region_eq hA hc (by decide))
  have hx3 : (reg m0 .rdx, 72) ∈ objs ps xs.length w m0 := by simp [objs]
  have l56 : (Sym.load 3 56 8).eval (siz.envAt k g st.data) = w := by
    rw [load_usize b3 (hW.usize_at hS hA (std_dirty hc) hx3 (by simp) hW.cwPtr), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l64 : (Sym.load 3 64 8).eval (siz.envAt k g st.data) = BitVec.ofNat 64 xs.length :=
    load_usize b3 (hW.usize_at hS hA (std_dirty hc) hx3 (by simp) hW.cwLen)
  refine At2.walk hp hA (cuts := cutsW) (jt := jtW) wSiz ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · have h0 := (zero_test _ hc1.1).mp rfl
    rw [hmul] at h0
    have := congrArg BitVec.toNat h0
    rw [hx, show (0 : BitVec 64).toNat = 0 from rfl] at this
    omega
  · have hdi : (reg st1.data .rdi).toNat = 8 * (n * ps.length) := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.bin .mul .W64 (.var 23) (.lit 8)) rfl, hmul, hx]
    refine Eventually.mono (malloc_call_of_rt (fun _ h => h) (fun _ h => .inl (.inl h)) (fun _ h => .inl h)
      (B := post) hC hSr hmal hA hstd (by decide +kernel) (by decide) hm hpc rfl rfl hdi
      (σs := [(25, .load 3 56 8), (26, .load 3 64 8)]) (j := 24) (p := 6) (lim := [(0, 0, 608)]) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (by decide)
      (fix' := (21, BitVec.ofNat 64 ps.length) :: fixL n ps.length xs.length w) (fun p hp d => ?_) (by omega)
      (ProverAsm.Runtime.CallRule.of hW.al hW.df))
      fun st2 h => ⟨_, h⟩
    simp only [fixL, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact h21
    · exact h22
    · exact h23
    · exact l56
    · exact l64

/-! ## To the head of the loop -/

/-- **A leaf's byte of a block**: a byte that was the runtime's or no data memory at the entry is not in the leaf's
ranges, which are on the frame and the result. -/
theorem lim_fixed (hC : Ctx 608 S [] σ0 m0) (hstd : StdCut 608 7 [1] [] σ0 S m0 c g) (hc : Std c = true)
    {lim : List (Nat × Nat × Nat)} (hl : WriteOk 7 [1] c lim = true) {d : MachineData} {a : BitVec 64}
    (h : InLim (c.envAt k g d) lim a) : ¬(σ0.own a ∨ Unm m0 a) := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hle := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rw [sizeAt_of hb'] at hle
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  have hq7 : q.1 < 7 := by
    rcases Nat.lt_or_ge q.1 6 with h | h
    · omega
    · have := (region_last hc h hb').1
      omega
  obtain ⟨-, hok⟩ := reg0_ok (k := k) (d := d) hC hstd hq7 hb
  rintro (h | h)
  · exact (hok i hi).2 h
  · have := (hok i hi).1
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

theorem no_region (hc : Std c = true) {d : MachineData} {Q : BitVec 64 → Nat → Prop} :
    ∀ r, 7 ≤ r → ∀ b z, (c.envAt k g d).regions[r]? = some (b, z) → Q b z := fun r hr b z hb => by
  have := (region_last (g := g) hc (by omega) hb).1
  omega

/-- **The buffer after a leaf.** -/
theorem buf_leaf (hC : Ctx 608 S [] σ0 m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own))
    (hstd : StdCut 608 7 [1] [] σ0 S m0 c g) (hc : Std c = true) {Sy : SState} {st' : MachineState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : WriteOk 7 [1] c lim = true) {tot : Nat} {p : BitVec 64} (hb : Buf1 rt σ0 m0 tot p st.data) :
    Buf1 rt σ0 m0 tot p st'.data ∧
      ∀ j < 8 * tot, st'.data.dmem.get? (p + BitVec.ofNat 64 j) = st.data.dmem.get? (p + BitVec.ofNat 64 j) := by
  obtain ⟨h0, h8, σ, hrt, hlive, hnb⟩ := hb
  exact ⟨⟨h0, h8, σ, rtOk_leaf hC hA hstd hm hw hl hrt (no_region hc), hlive, hnb.kept (hm.kept_ro hA.wf)⟩,
    fun j hj => hm.sameOutside_within hA.wf hw _ fun h => lim_fixed hC hstd hc hl h (hnb.2.2 j hj).1⟩

/-- **To the head of the loop** from a cut with six regions, for a position `i` that is left. -/
theorem to_head (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std c = true)
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data)
    (hpc : st1.pc = Host.addrOf (k + lp.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs c lp 6 Sy lim = true) (hl : LimOk c lim = true)
    (hcov : (c.dirty ++ lim).all (covered σs [] c lp) = true) {i : Nat} (hi : i < ps.length)
    (h17 : gOf σs (c.envAt k g st.data) 17 = g 17) (h5 : gOf σs (c.envAt k g st.data) 5 = g 5)
    (h9 : gOf σs (c.envAt k g st.data) 9 = g 9)
    (h20 : gOf σs (c.envAt k g st.data) 20 = off (reg m0 .r9) (8 * i))
    (hP : Loop rt σ0 m0 n ps xs.length w i i (gOf σs (c.envAt k g st.data)) st1.data) :
    At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) lp (AtHead rt σ0 m0 n ps xs.length w i)
      (gOf σs (c.envAt k g st.data)) st1 (rtRel σ0.own) := by
  have hC := hW.ctx hS
  have hx : (reg m0 .r9, 8 * ps.length) ∈ objs ps xs.length w m0 := by simp [objs]
  have hx1 : (reg m0 .r9, 8 * ps.length) ∈ (objs ps xs.length w m0).tail := by simp [objs]
  have hmine : ∀ u < 8, Mine [] σ0 S m0 (off (reg m0 .r9) (8 * i) + BitVec.ofNat 64 u) := fun u hu => by
    rw [off, addr_add]
    exact hW.mine hS hx (by show 8 * i + u < 8 * ps.length; omega)
  have hnwA := (hW.apart _ hx).1.1
  have hres := hW.res _ hx1
  have hto : (off (reg m0 .r9) (8 * i)).toNat = (reg m0 .r9).toNat + 8 * i := by
    unfold NoWrap at hnwA
    exact toNat_add_ofNat _ _ (by dsimp only at hnwA; omega)
  have e9 : g 9 = reg m0 .r9 := hA.fixed.regs .r9
  refine hA.next (B := lp) hm hpc hok ?_ (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) .inr) ⟨hP, h20⟩
  · refine fresh_word hW hS (by decide +kernel) rfl rfl (h17.trans (base17 hA)) (h5.trans (hA.fixed.regs .rdi))
      ?_ ?_ ?_ ?_
    · rw [h20]
      unfold NoWrap at hnwA ⊢
      dsimp only at hnwA
      omega
    · rw [h20]; exact hmine
    · rw [h20]
      unfold Apart at hres ⊢
      dsimp only at hres
      omega
    · rw [h20]
      exact fun u hu => mine_leaf hC hA (std_dirty hc) hm (edgeOk2_within hok) hl (hmine u hu)
  · obtain rfl := List.mem_singleton.mp hq
    show BinOp.apply .add .W64 (gOf σs (c.envAt k g st.data) 9) (gOf σs (c.envAt k g st.data) 28) =
      gOf σs (c.envAt k g st.data) 20 + BitVec.ofInt 64 0
    rw [h9, hP.2.2.2.1, h20, e9, ProverX64V3Clmul.Trace.add_apply]
    exact (BitVec.add_zero _).symm

sym_walk wPost := run code jtW cutsW post.i post.S

/-- **After `malloc`**: a null block ends at `handle_error`. A block is the buffer, and the loop starts. -/
theorem post_step (hp : Placed code k) (hW : Whole rt S σ0 N n ps xs w m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) post
      (AllocdPost rt σ0 m0 [] [] ((21, BitVec.ofNat 64 ps.length) :: fixL n ps.length xs.length w) 24
        (8 * (n * ps.length))) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AllocAbort st' ∨ ∃ g', At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) lp
      (AtHead rt σ0 m0 n ps xs.length w 0) g' st' (rtRel σ0.own)) st := by
  have hC := hW.ctx hS
  have hc : Std post = true := by decide +kernel
  have hstd := std_cut hW.toArmPre hS hA hc fun h => absurd h (by decide)
  obtain ⟨hdf, -, f, σ, hrt, -, hcase⟩ := hA.p
  have h21 : g 21 = BitVec.ofNat 64 ps.length := f (21, BitVec.ofNat 64 ps.length) (by simp)
  have h22 : g 22 = BitVec.ofNat 64 n := f (22, BitVec.ofNat 64 n) (by simp [fixL])
  have hcl := hW.cnt_lt
  have hn0 := hW.n0
  have hp0 := hW.ps0
  have hnl := hW.cwn.1
  refine At2.walk hp hA (cuts := cutsW) (jt := jtW) wPost ⟨rfl, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc1, hpc⟩ => ?_, fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨hm, hc1, hpc⟩ => ?_,
    trivial⟩
  · exact .done _ (.inl (.of_raw hpc.1 (by
      rw [show reg st1.data .rdi = 8#64 from hm.regs .rdi (.lit 8) rfl]
      decide) (hcase.resolve_right fun h => h.1 ((zero_test (.var 24) hc1.1).mp rfl)).2.2))
  · have h0 : g 21 = 0 := (zero_test (.var 21) hc1.1).mp rfl
    have := congrArg BitVec.toNat (h21.symm.trans h0)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0 : BitVec 64).toNat = 0 from rfl] at this
    omega
  · have h0 : g 22 = 0 := (zero_test (.var 22) hc1.1).mp rfl
    have := congrArg BitVec.toNat (h22.symm.trans h0)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl, show (0 : BitVec 64).toNat = 0 from rfl] at this
    omega
  · have h0 : g 24 ≠ 0 := fun h => by
      have := (zero_test (.var 24) hc1.2.2.1).mpr h
      cases this
    obtain ⟨-, hl, hnb, h8⟩ := hcase.resolve_left fun h => h0 h.1
    have hok : edgeOk2 [(20, .var 9), (27, .bin .shl .W64 (.var 21) (.lit 3)), (28, .lit 0), (29, .lit 0)] post lp 6
        wPost.S2 [(0, 0, 608)] = true := by decide +kernel
    have hb := (buf_leaf hC hA hstd hc hm (edgeOk2_within hok) (by decide +kernel) ⟨h0, h8, σ, hrt, hl, hnb⟩).1
    refine .done _ (.inr ⟨_, to_head hW.toArmPre hS hA hc hm hpc hok (by decide +kernel) (by decide +kernel) hp0
      rfl rfl rfl ((hA.fixed.regs .r9).trans (BitVec.add_zero _).symm)
      ⟨(df_leaf hm).trans hdf, fun p hp => ?_, ?_, rfl, ?_, hb,
        fun j hj => absurd hj (by rw [Nat.zero_mul]; exact Nat.not_lt_zero _)⟩⟩)
    · have := f p (List.mem_cons_of_mem _ hp)
      simp only [fixL, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact this
    · show BinOp.apply .shl .W64 (g 21) (BitVec.ofNat 64 3) = _
      rw [h21]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount .W64 3#64 = 3 from by decide, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := ps.length) (by omega)]
      congr 1
      omega
    · show BitVec.ofNat 64 0 = BitVec.ofNat 64 (0 * n)
      rw [Nat.zero_mul]

end

end

end ProverAsm.Commit.X64.Rows
