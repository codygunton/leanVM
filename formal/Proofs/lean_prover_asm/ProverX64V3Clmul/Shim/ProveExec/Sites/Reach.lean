module

public import ProverX64V3Clmul.Shim.ProveExec.Sites.Pad
public meta import ProverX64V3Clmul.Shim.ProveExec.Sites.Pad
public import ProverAsm.Runtime.LibcWitness.Pool
public import ProverAsm.Heavy

/-!
# The code before the calls of the C library in `cpu::prove_execution`

What each call site needs of the frame and the registers, read off the blocks that lead to it: the pad tail's
frame words (`pad_frame`) and its loop's registers (`pad_enter`), `malloc`'s size (`powers_args`), `memcpy`'s arguments
(`copy_args`), the pages' loop (`page_enter`, `page_load`). Region 0 is the frame's first 2208 bytes, at RSP.
-/

namespace ProverX64V3Clmul.Shim.ProveExec.Sites

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)
open ProverX64V3Clmul.Shim.Drop (wf_of_list loadW)
open ProverX64V3Clmul.Shim.Drop.Trace (sl sl_in sl_len Runs bytes_of_wordAt)

@[expose] public section

/-! ## The blocks -/

/-- A block that reads and writes the frame alone. -/
abbrev fr0 (known : List (Reg64 × Sym) := []) : SState := init [2208] ((.rsp, .ptr 0 0) :: known)

/-- A block that also reads the GOT slot `g` of `l`. -/
abbrev frG (g l : Label) : SState :=
  (init [2208, 8] [(.rsp, .ptr 0 0)] [] [] [(.label g, 1, 0)]).withKnownBytes 1 0 8 (.label l)

/-- `1038` to `1050`: the pad tail's slice at 1344, the pair at 2192, its address at 320. -/
theorem s1 : Runs (sl pe 1038 12) fr0 fun S' x => x = .fall ∧ S'.reg .rsp = some (.ptr 0 0) ∧
    S'.reg .r14 = some (.reg .r14) ∧
    ∀ p ∈ ([(1344, .reg .rbx), (1352, .lit 65536), (1360, .reg .r14), (2192, .ptr 0 240), (2200, .ptr 0 1344),
      (320, .ptr 0 2192)] : List (Nat × Sym)), ∀ t < 8, findWrite 0 (p.1 + t) S'.mem = some (p.2, t) := by
  decide +kernel

/-- `1178` to `1186`: the loop's registers. -/
theorem s2 : Runs (sl pe 1178 4) (frG "memset@GOTPCREL" "memset") fun S' x => x = .jump ".LCpuProveExecution_193" ∧
    S'.mem = [] ∧ S'.reg .rsp = some (.ptr 0 0) ∧ S'.reg .rbx = some (.reg .rbx) ∧ S'.reg .r14 = some (.load 0 320 8) ∧
    S'.reg .r15 = some (.lit 0) ∧ S'.reg .rbp = some (.label "memset") := by
  decide +kernel

/-- `size > 2 ^ 61 - 1`, as `seta` sets it. -/
abbrev over : SBool := .and (.not (.cmp .ult .W64 (.reg .rsi) (.lit 2305843009213693951)))
  (.not (.cmp .eq .W64 (.reg .rsi) (.lit 2305843009213693951)))

/-- `166` to `176`: the capacity's test and its store at 160. -/
theorem s3 : Runs (sl pe 166 10) (fr0 [(.rbp, .lit 2305843009213693951), (.rcx, .lit 9223372036854775808)]) fun S' x =>
    (∃ A, x = .cond (.cmp .eq .W8 (.bin .or .W8 A (.bin .merge .W8 (.reg .rax) (.ite over (.lit 1) (.lit 0)))) (.lit 0))
      ".LCpuProveExecution_22") ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ S'.reg .rbx = some (.bin .mul .W64 (.reg .rsi) (.lit 8)) ∧
    ∀ t < 8, findWrite 0 (160 + t) S'.mem = some (.reg .rsi, t) := by
  refine ⟨_, _, rfl, ⟨_, rfl⟩, rfl, rfl, ?_⟩
  decide +kernel

/-- `179` to `184`: the test for zero; the store at 104 is not the size's. -/
theorem s4 : Runs (sl pe 179 5) fr0 fun S' x =>
    x = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)) ".LCpuProveExecution_25" ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ S'.reg .rbx = some (.reg .rbx) ∧ S'.mem = [⟨0, 104, 8, .load 0 632 8⟩] := by
  decide +kernel

/-- `184` to the call at `186`. -/
theorem s5 : Runs (sl pe 184 2) (init []) fun S' x => x = .fall ∧ S'.mem = [] ∧ S'.reg .rsp = some (.reg .rsp) ∧
    S'.reg .rdi = some (.reg .rbx) := by
  decide +kernel

/-- `2624` to the call at `2631`: region 1 the program, at the address in the frame's word 192. -/
theorem s6 : Runs (sl pe 2624 7) (init [2208, 296] [(.rsp, .ptr 0 0)] [] [] [(.load 0 192 8, 1, 0)]) fun S' x =>
    x = .fall ∧ S'.reg .rsp = some (.ptr 0 0) ∧ S'.reg .rdi = some (.ptr 0 480) ∧ S'.reg .rsi = some (.load 0 192 8) ∧
    S'.reg .rdx = some (.lit 296) := by
  decide +kernel

/-- `2632` to `2637`: the pages' `Vec`. -/
theorem s7 : Runs (sl pe 2632 5) (frG "free@GOTPCREL" "free") fun S' x =>
    x = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 0 496 8) (.load 0 496 8)) (.lit 0)) ".LCpuProveExecution_431" ∧
    S'.mem = [] ∧ S'.reg .rsp = some (.ptr 0 0) ∧ S'.reg .rbx = some (.load 0 488 8) ∧
    S'.reg .r14 = some (.load 0 496 8) ∧ S'.reg .r12 = some (.label "free") := by
  decide +kernel

/-- `2637` to `2639`: the index from zero. -/
theorem s8 : Runs (sl pe 2637 2) (init []) fun S' x => x = .fall ∧ S'.mem = [] ∧
    Keeps [.rsp, .rbx, .r14, .r12] S' ∧ S'.reg .r15 = some (.lit 0) := by
  decide +kernel

/-- `2639` to the call at `2642`: region 0 the page's pointer. -/
theorem s9 : Runs (sl pe 2639 3)
    (init [8] [] [] [] [(.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .r15) (.lit 8)), 0, 0)]) fun S' x =>
    x = .fall ∧ S'.mem = [] ∧ Keeps [.rsp, .rbx, .r14, .r12] S' ∧
    S'.reg .r15 = some (.bin .add .W64 (.reg .r15) (.lit 1)) ∧ S'.reg .rdi = some (.load 0 0 8) := by
  decide +kernel

theorem reach_code : pe[179]? = some (.label ".LCpuProveExecution_22") ∧
    pe[191]? = some (.label ".LCpuProveExecution_25") ∧ pe[1186]? = some (.label ".LCpuProveExecution_193") ∧
    2700 ≤ pe.length := by
  decide +kernel

/-! ## The machine -/

/-- The frame's first 2208 bytes are data memory and do not wrap around. -/
def FrameOk (m : MachineData) : Prop := Mapped m.dmem (rspOf m) 2208 ∧ NoWrap (rspOf m) 2208

section
variable [Host] {k : Nat} {st : MachineState}

/-- A block that is no call. -/
theorem blkE (hp : NativeRustcX64.Placed pe k) {i c : Nat} {S0 S' : SState} {x : Exit} {env : Env}
    (hx : exec (sl pe i c) S0 = some (S', x)) (hi : i + c ≤ 2700) (hc : 0 < c) (hnc : ∀ l, x ≠ .call l)
    (hwf : env.WF) (hm : Match env S0 st.data) (hpc : st.pc = Host.addrOf (k + i)) {R : MachineState → Prop}
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + (i + c))) st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hl := reach_code.2.2.2
  refine exec_at (sl_in hp (by omega) hc) hx hwf (fun l h => absurd h (hnc l)) hpc hm fun st' hm' hpc' => ?_
  rw [sl_len (by omega), Nat.add_assoc] at hpc'
  exact cont st' hm' hpc'

omit [Host] in
theorem wf_fr [Kraken.Labels] {m : MachineData} (h : FrameOk m) :
    (Env.ofMachine m [(rspOf m, 2208)] (fun _ => 0) 0).WF :=
  wf_of_list (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact h) (List.pairwise_singleton _ _)

omit [Host] in
theorem wf_fr2 [Kraken.Labels] {m : MachineData} {b : BitVec 64} {n : Nat} (h : FrameOk m) (hb : Mapped m.dmem b n)
    (hn : NoWrap b n) (ha : Apart (rspOf m) 2208 b n) :
    (Env.ofMachine m [(rspOf m, 2208), (b, n)] (fun _ => 0) 0).WF :=
  wf_of_list (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h
    · exact ⟨hb, hn⟩) (List.pairwise_pair.mpr ha)

omit [Host] in
/-- The start state of a block that reads the GOT slot of `l`. -/
theorem match_frG [Kraken.Labels] {m : MachineData} {l g : Label} (hg : gotLabel l = g)
    (hw : ProverAsm.Runtime.WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat) :
    Match (Env.ofMachine m [(rspOf m, 2208), (gotAddr l, 8)] (fun _ => 0) 0) (frG g l) m := by
  subst hg
  have hm := match_ofMachine (m := m) (regions := [(rspOf m, 2208), (gotAddr l, 8)]) (vars := fun _ => 0) (ret := 0)
    (sregions := [2208, 8]) (known := [(.rsp, .ptr 0 0)]) (labels := []) (bounds := [])
    (aliases := [(.label (gotLabel l), 1, 0)]) ⟨rfl, rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩
  exact hm.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label l) fun j hj => by
    rw [Nat.zero_add]; exact bytes_of_wordAt hw j hj

omit [Host] in
/-- The load of a word of a region. -/
theorem load_at [Kraken.Labels] {m : MachineData} {rs : List (BitVec 64 × Nat)} {b : BitVec 64} {r o n v : Nat}
    (h : rs[r]? = some (b, n)) (hw : ProverAsm.Runtime.WordAt m.dmem (b + BitVec.ofNat 64 o) 8 v) :
    (Env.ofMachine m rs (fun _ => 0) 0).load r o 8 = BitVec.ofNat 64 v := by
  rw [loadW, Env.base_ofMachine m rs (fun _ => 0) 0 h]
  show BitVec.ofNat 64 (wordOf m.dmem _ 8) = _
  rw [hw.2]

omit [Host] in
theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] in
/-- An address in region 0. -/
theorem ptr_eval [Kraken.Labels] {m : MachineData} {b : BitVec 64} {n o : Nat} {z : Int} {rs : List (BitVec 64 × Nat)}
    (hz : BitVec.ofInt 64 z = BitVec.ofNat 64 o) :
    (Sym.ptr 0 z).eval (Env.ofMachine m ((b, n) :: rs) (fun _ => 0) 0) = b + BitVec.ofNat 64 o := by
  show b + BitVec.ofInt 64 z = _
  rw [hz]

/-- **The pad tail's frame words**: R14 the padding's length, RBX its slice. The pair at 2192 is `(RSP+240, RSP+1344)`,
and its address goes to 320. -/
theorem pad_frame (hp : NativeRustcX64.Placed pe k) (hpc : st.pc = Host.addrOf (k + 1038)) (hF : FrameOk st.data) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 1050) ∧ rspOf s.data = rspOf st.data ∧
      reg s.data .r14 = reg st.data .r14 ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 1344#64) 8 (reg st.data .rbx).toNat ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 1352#64) 8 65536 ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 1360#64) 8 (reg st.data .r14).toNat ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 2192#64) 8 (rspOf st.data + 240#64).toNat ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 2200#64) 8 (rspOf st.data + 1344#64).toNat ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 320#64) 8 (rspOf st.data + 2192#64).toNat) st := by
  obtain ⟨S1, x1, hx, rfl, hrsp, h14, hw⟩ := s1
  refine blkE hp hx (by decide) (by decide) nofun (wf_fr hF)
    (match_ofMachine ⟨rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial) hpc fun s M hpc1 => ?_
  have W : ∀ (o : Nat) (v : Sym), (∀ t < 8, findWrite 0 (o + t) S1.mem = some (v, t)) → o + 8 ≤ 2208 →
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + BitVec.ofNat 64 o) 8
        (v.eval (Env.ofMachine st.data [(rspOf st.data, 2208)] (fun _ => 0) 0)).toNat := fun o v h ho =>
    wordAt_of_write M (r := 0) rfl ho h (Nat.mod_eq_of_lt (BitVec.isLt _))
  have P : ∀ {o : Nat} {z : Int}, BitVec.ofInt 64 z = BitVec.ofNat 64 o → rspOf st.data + BitVec.ofNat 64 o =
      (Sym.ptr 0 z).eval (Env.ofMachine st.data [(rspOf st.data, 2208)] (fun _ => 0) 0) := fun h => (ptr_eval h).symm
  refine .done _ ⟨hpc1, (M.regs _ _ hrsp).trans (BitVec.add_zero _), M.regs _ _ h14, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact W 1344 _ (hw (1344, .reg .rbx) (by simp)) (by decide)
  · exact W 1352 _ (hw (1352, .lit 65536) (by simp)) (by decide)
  · exact W 1360 _ (hw (1360, .reg .r14) (by simp)) (by decide)
  · rw [P (o := 240) (z := 240) (by decide)]
    exact W 2192 _ (hw (2192, .ptr 0 240) (by simp)) (by decide)
  · rw [P (o := 1344) (z := 1344) (by decide)]
    exact W 2200 _ (hw (2200, .ptr 0 1344) (by simp)) (by decide)
  · rw [P (o := 2192) (z := 2192) (by decide)]
    exact W 320 _ (hw (320, .ptr 0 2192) (by simp)) (by decide)

/-- **The pad tail's loop is entered** with R14 the pair's address, R15 zero and RBP `memset`'s address. -/
theorem pad_enter (hp : NativeRustcX64.Placed pe k) (hpc : st.pc = Host.addrOf (k + 1178)) (hF : FrameOk st.data)
    (hs : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 320#64) 8 (rspOf st.data + 2192#64).toNat)
    (hg : ProverAsm.Runtime.WordAt st.data.dmem (gotAddr "memset") 8 (Kraken.label! "memset").toBitVec.toNat)
    (hgn : NoWrap (gotAddr "memset") 8) (hga : Apart (rspOf st.data) 2208 (gotAddr "memset") 8) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 1186) ∧ s.data.dmem = st.data.dmem ∧
      s.data.df = st.data.df ∧ rspOf s.data = rspOf st.data ∧ reg s.data .rbx = reg st.data .rbx ∧
      reg s.data .r14 = rspOf st.data + 2192#64 ∧ reg s.data .r15 = 0#64 ∧
      reg s.data .rbp = (Kraken.label! "memset").toBitVec) st := by
  obtain ⟨S1, x1, hx, rfl, hmem, hrsp, hbx, h14, h15, hbp⟩ := s2
  have hwf := wf_fr2 hF hg.1 hgn hga
  refine blkE hp hx (by decide) (by decide) nofun hwf (match_frG (by decide) hg) hpc fun s M hpc1 => ?_
  exact .done _ ⟨hpc1.trans (hp.label reach_code.2.2.1), M.dmem_eq hwf hmem, M.df,
    (M.regs _ _ hrsp).trans (BitVec.add_zero _), M.regs _ _ hbx,
    (M.regs _ _ h14).trans ((load_at (r := 0) rfl hs).trans (ofNat_toNat64 _)), M.regs _ _ h15, M.regs _ _ hbp⟩

omit [Host] in
/-- The low bit of a register whose low byte is written over. -/
theorem replaceLow_bit0 (x : BitVec 64) (y : BitVec 8) : (x.replaceLow y)[0] = y[0] := by
  have h : (x.replaceLow y).getLsbD 0 = y.getLsbD 0 := by
    simp only [BitVec.replaceLow, BitVec.drop, BitVec.getLsbD_setWidth, show 0 < 64 from by decide, decide_true,
      Bool.true_and]
    have e : ∀ n (y : BitVec n) (z : BitVec 8), y.append z = y ++ z := fun _ _ _ => rfl
    rw [e, BitVec.getLsbD_append]
    rfl
  rwa [BitVec.getLsbD_eq_getElem (by decide), BitVec.getLsbD_eq_getElem (by decide)] at h

omit [Host] in
/-- With the size's bit set, the test of the two bits fails. -/
theorem over_false [Kraken.Labels] {env : Env} {A : Sym} (h : over.eval env = true) :
    (SBool.cmp .eq .W8 (.bin .or .W8 A (.bin .merge .W8 (.reg .rax) (.ite over (.lit 1) (.lit 0)))) (.lit 0)).eval env =
      false := by
  have e : (Sym.ite over (.lit 1) (.lit 0)).eval env = 1#64 := by
    show (if over.eval env then _ else _) = _
    rw [h]
    rfl
  show CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (A.eval env) (BinOp.apply .merge .W8 (env.regs .rax)
    ((Sym.ite over (.lit 1) (.lit 0)).eval env))) 0#64 = false
  rw [e]
  simp only [CmpOp.apply, beq_eq_false_iff_ne]
  intro h0
  have := congrArg (fun x : BitVec Width.W8.bits => x.getLsbD 0) h0
  simp [BinOp.apply, low, ext, replaceLow_bit0] at this

/-- **`malloc`'s size at `186`**: from the capacity `n` in RSI, the run reaches the call only with `0 < n < 2 ^ 61`, RDI
`8 * n` and `n` in the frame's word 160. The other two ends are the overflow's panic (`176`) and the empty table. -/
theorem powers_args (hp : NativeRustcX64.Placed pe k) (hpc : st.pc = Host.addrOf (k + 166)) (hF : FrameOk st.data)
    (hbp : reg st.data .rbp = 2305843009213693951#64) (hcx : reg st.data .rcx = 9223372036854775808#64) :
    let n := (reg st.data .rsi).toNat
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 176) ∨ s.pc = Host.addrOf (k + 191) ∨
      s.pc = Host.addrOf (k + 186) ∧ rspOf s.data = rspOf st.data ∧ s.data.df = st.data.df ∧ 0 < n ∧ n < 2 ^ 61 ∧
        (reg s.data .rdi).toNat = 8 * n ∧
        ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 160#64) 8 n) st := by
  intro n
  obtain ⟨S1, x1, hx, ⟨A, rfl⟩, hrsp, hbx, hw⟩ := s3
  refine blkE hp hx (by decide) (by decide) nofun (wf_fr hF) (match_ofMachine ⟨rfl, trivial⟩
    ⟨(BitVec.add_zero _).symm, hbp, hcx, trivial⟩ trivial trivial trivial) hpc fun s M hpc1 => ?_
  have hW : ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 160#64) 8 n :=
    wordAt_of_write M (r := 0) rfl (by decide) hw (Nat.mod_eq_of_lt (BitVec.isLt _))
  by_cases ho : over.eval (Env.ofMachine st.data [(rspOf st.data, 2208)] (fun _ => 0) 0) = true
  · simp only [PcOk, over_false ho, Bool.false_eq_true, ↓reduceIte] at hpc1
    exact .done _ (.inl hpc1)
  have hn : n < 2 ^ 61 := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs, Bool.and_eq_true, Bool.not_eq_true',
      not_and, Bool.not_eq_false, beq_iff_eq, BitVec.ult_eq_decide, decide_eq_false_iff_not] at ho
    show (st.data.regs.get64 .rsi).toNat < _
    by_cases hlt : (st.data.regs.get64 .rsi).toNat < 2305843009213693951
    · omega
    · rw [ho hlt]
      decide
  simp only [PcOk] at hpc1
  split at hpc1
  case isFalse => exact .done _ (.inl hpc1)
  have r1 : rspOf s.data = rspOf st.data := (M.regs _ _ hrsp).trans (BitVec.add_zero _)
  have hb : (reg s.data .rbx).toNat = 8 * n := by
    rw [show reg s.data .rbx = _ from M.regs _ _ hbx]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, BitVec.toNat_mul, BitVec.toNat_ofNat]
    show n * (8 % 2 ^ 64) % 2 ^ 64 = _
    omega
  have hF1 : FrameOk s.data := by
    unfold FrameOk
    rw [r1]
    exact ⟨fun i hi => M.kept (wf_fr hF) _ (hF.1 i hi), hF.2⟩
  obtain ⟨S2, x2, hx2, rfl, hrsp2, hbx2, hm2⟩ := s4
  refine blkE hp hx2 (by decide) (by decide) nofun (wf_fr hF1) (match_ofMachine ⟨rfl, trivial⟩
    ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial) (hpc1.trans (hp.label reach_code.1)) fun s2 M2 hpc2 => ?_
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)).eval
      (Env.ofMachine s.data [(rspOf s.data, 2208)] (fun _ => 0) 0) = decide (n = 0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, BitVec.and_self]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [show (s.data.regs.get64 .rbx).toNat = 8 * n from hb] at this
      simp at this
      omega
    · intro h
      exact BitVec.eq_of_toNat_eq (by rw [show (s.data.regs.get64 .rbx).toNat = 8 * n from hb, h]; rfl)
  simp only [PcOk, hz] at hpc2
  by_cases h0 : n = 0
  · rw [ite_eq_left (decide_eq_true h0)] at hpc2
    exact .done _ (.inr (.inl (hpc2.trans (hp.label reach_code.2.1))))
  rw [ite_eq_right (by simpa using h0)] at hpc2
  have hso := M2.sameOutside_within (wf_fr hF1).toWFRo (lim := [(0, 104, 112)]) (by rw [writesWithin, hm2]; decide)
  have hW2 : ProverAsm.Runtime.WordAt s2.data.dmem (rspOf st.data + 160#64) 8 n := by
    refine ProverAsm.Runtime.WordAt.of_sameOutside hW hso fun i hi _ ⟨q, hq, b, sz, hb', h1, h2⟩ => ?_
    rw [List.mem_singleton] at hq
    subst hq
    cases hb'
    have := hF.2
    unfold NoWrap at this
    rw [r1] at h2
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h2
    omega
  obtain ⟨S3, x3, hx3, rfl, hm3, hrsp3, hdi⟩ := s5
  refine blkE hp hx3 (by decide) (by decide) nofun (Env.wf_nil _ (fun _ => 0) 0) (match_nil _ 0) hpc2 fun s3 M3 hpc3 => ?_
  refine .done _ (.inr (.inr ⟨hpc3, (M3.regs _ _ hrsp3).trans ((M2.regs _ _ hrsp2).trans ((BitVec.add_zero _).trans r1)),
    M3.df.trans (M2.df.trans M.df), by omega, hn, ?_, by rw [M3.dmem_eq (Env.wf_nil _ _ _) hm3]; exact hW2⟩))
  rw [show reg s3.data .rdi = _ from M3.regs _ _ hdi, ← hb]
  exact congrArg BitVec.toNat (M2.regs _ _ hbx2)

/-- **`memcpy`'s arguments at `2631`**: 296 bytes from the program `src` (the frame's word 192) to RSP+480; both areas
are data memory and apart. -/
theorem copy_args (hp : NativeRustcX64.Placed pe k) (hpc : st.pc = Host.addrOf (k + 2624)) (hF : FrameOk st.data)
    {src : BitVec 64} (hs : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 192#64) 8 src.toNat)
    (hm : Mapped st.data.dmem src 296) (hn : NoWrap src 296) (ha : Apart (rspOf st.data) 2208 src 296) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 2631) ∧ rspOf s.data = rspOf st.data ∧
      s.data.df = st.data.df ∧ reg s.data .rdi = rspOf st.data + 480#64 ∧ reg s.data .rsi = src ∧
      reg s.data .rdx = 296#64 ∧ Mapped s.data.dmem (rspOf st.data + 480#64) 296 ∧ Mapped s.data.dmem src 296 ∧
      NoWrap (rspOf st.data + 480#64) 296 ∧ Apart (rspOf st.data + 480#64) 296 src 296) st := by
  obtain ⟨S1, x1, hx, rfl, hrsp, hdi, hsi, hdx⟩ := s6
  have hl : (Env.ofMachine st.data [(rspOf st.data, 2208), (src, 296)] (fun _ => 0) 0).load 0 192 8 = src :=
    (load_at (r := 0) rfl hs).trans (ofNat_toNat64 _)
  have hwf := wf_fr2 hF hm hn ha
  refine blkE hp hx (by decide) (by decide) nofun hwf (match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial ⟨hl.trans (BitVec.add_zero _).symm, trivial⟩) hpc
    fun s M hpc1 => ?_
  have hnw := hF.2
  unfold NoWrap at hnw
  have h480 : (rspOf st.data + 480#64).toNat = (rspOf st.data).toNat + 480 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine .done _ ⟨hpc1, (M.regs _ _ hrsp).trans (BitVec.add_zero _), M.df,
    (M.regs _ _ hdi).trans (ptr_eval (o := 480) (by decide)), (M.regs _ _ hsi).trans hl,
    M.regs _ _ hdx, fun i hi => ?_, fun i hi => M.kept hwf _ (hm i hi), ?_, ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact M.kept hwf _ (hF.1 _ (by omega))
  · unfold NoWrap
    omega
  · unfold Apart at ha ⊢
    omega

/-- **The pages' loop is entered** with RBX the pages' buffer, R14 their count, R15 zero and R12 `free`'s address; with no
page the run goes past it. -/
theorem page_enter (hp : NativeRustcX64.Placed pe k) (hpc : st.pc = Host.addrOf (k + 2632)) (hF : FrameOk st.data)
    {b c : BitVec 64} (hb : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 488#64) 8 b.toNat)
    (hc : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 496#64) 8 c.toNat)
    (hg : ProverAsm.Runtime.WordAt st.data.dmem (gotAddr "free") 8 (Kraken.label! "free").toBitVec.toNat)
    (hgn : NoWrap (gotAddr "free") 8) (hga : Apart (rspOf st.data) 2208 (gotAddr "free") 8) :
    Eventually (step1 Host.exe) (fun s => s.data.dmem = st.data.dmem ∧ rspOf s.data = rspOf st.data ∧
      s.data.df = st.data.df ∧ (s.pc = Kraken.label! ".LCpuProveExecution_431" ∨
        s.pc = Host.addrOf (k + 2639) ∧ reg s.data .rbx = b ∧ reg s.data .r14 = c ∧ reg s.data .r15 = 0#64 ∧
          reg s.data .r12 = (Kraken.label! "free").toBitVec)) st := by
  obtain ⟨S1, x1, hx, rfl, hmem, hrsp, hbx, h14, h12⟩ := s7
  have hwf := wf_fr2 hF hg.1 hgn hga
  refine blkE hp hx (by decide) (by decide) nofun hwf (match_frG (by decide) hg) hpc fun s M hpc1 => ?_
  have hd := M.dmem_eq hwf hmem
  have hr : rspOf s.data = rspOf st.data := (M.regs _ _ hrsp).trans (BitVec.add_zero _)
  simp only [PcOk] at hpc1
  split at hpc1
  · exact .done _ ⟨hd, hr, M.df, .inl hpc1⟩
  obtain ⟨S2, x2, hx2, rfl, hmem2, hk2, h15⟩ := s8
  refine blkE hp hx2 (by decide) (by decide) nofun (Env.wf_nil _ (fun _ => 0) 0) (match_nil _ 0) hpc1 fun s2 M2 hpc2 => ?_
  have kp : ∀ r ∈ [Reg64.rsp, .rbx, .r14, .r12], s2.data.regs.get64 r = s.data.regs.get64 r := fun r hr =>
    M2.regs _ _ (hk2 r hr)
  exact .done _ ⟨(M2.dmem_eq (Env.wf_nil _ _ _) hmem2).trans hd, (kp .rsp (by simp)).trans hr, M2.df.trans M.df,
    .inr ⟨hpc2, (kp .rbx (by simp)).trans ((M.regs _ _ hbx).trans ((load_at (r := 0) rfl hb).trans (ofNat_toNat64 _))),
      (kp .r14 (by simp)).trans ((M.regs _ _ h14).trans ((load_at (r := 0) rfl hc).trans (ofNat_toNat64 _))),
      M2.regs _ _ h15, (kp .r12 (by simp)).trans (M.regs _ _ h12)⟩⟩

/-- **`free`'s argument at `2642`**: page R15 of the buffer at RBX. -/
theorem page_load (hp : NativeRustcX64.Placed pe k) (hpc : st.pc = Host.addrOf (k + 2639)) {p : BitVec 64}
    (hw : ProverAsm.Runtime.WordAt st.data.dmem (reg st.data .rbx + reg st.data .r15 * 8#64) 8 p.toNat)
    (hn : NoWrap (reg st.data .rbx + reg st.data .r15 * 8#64) 8) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 2642) ∧ s.data.dmem = st.data.dmem ∧
      s.data.df = st.data.df ∧ rspOf s.data = rspOf st.data ∧ reg s.data .rdi = p ∧
      reg s.data .rbx = reg st.data .rbx ∧ reg s.data .r14 = reg st.data .r14 ∧
      reg s.data .r12 = reg st.data .r12 ∧ reg s.data .r15 = reg st.data .r15 + 1#64) st := by
  obtain ⟨S1, x1, hx, rfl, hmem, hk, h15, hdi⟩ := s9
  have hwf : (Env.ofMachine st.data [(reg st.data .rbx + reg st.data .r15 * 8#64, 8)] (fun _ => 0) 0).WF :=
    wf_of_list (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact ⟨hw.1, hn⟩) (List.pairwise_singleton _ _)
  refine blkE hp hx (by decide) (by decide) nofun hwf (match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial
    ⟨?_, trivial⟩) hpc fun s M hpc1 => ?_
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    exact (BitVec.add_zero _).symm
  refine .done _ ⟨hpc1, M.dmem_eq hwf hmem, M.df, M.regs _ _ (hk .rsp (by simp)),
    (M.regs _ _ hdi).trans ((load_at (r := 0) rfl (by rw [BitVec.add_zero]; exact hw)).trans (ofNat_toNat64 _)),
    M.regs _ _ (hk .rbx (by simp)), M.regs _ _ (hk .r14 (by simp)), M.regs _ _ (hk .r12 (by simp)), ?_⟩
  rw [show reg s.data .r15 = _ from M.regs _ _ h15]
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]

end

#guard_axioms pad_frame
#guard_axioms pad_enter
#guard_axioms powers_args
#guard_axioms copy_args
#guard_axioms page_enter
#guard_axioms page_load

end

end ProverX64V3Clmul.Shim.ProveExec.Sites
