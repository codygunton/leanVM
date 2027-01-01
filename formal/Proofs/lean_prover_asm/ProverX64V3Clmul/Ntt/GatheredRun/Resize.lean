module

public import ProverX64V3Clmul.Ntt.GatheredRun.ResizeWalks
public import ProverX64V3Clmul.Ntt.GatheredRun.Seg3
public import ProverX64V3Clmul.Ntt.Transpose.Zero
public import ProverAsm.Runtime.X64.CallRule
import all ProverX64V3Clmul.Ntt.GatheredRun.ResizeWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: the resize of its lines

`resize_run`: from the lines ready (`Ready`) to directive 87 with a length that is enough (`Sized`). The code writes the
new lines, the cell's length, and the stack of `memset`: all in the claim's footprint.

`ResizeAt` holds what the code needs of memory: where the frame, the cell, the lines and the GOT slot of `memset` are.
`ResizeAt.of` proves it from what `LocalJob.walk` gives. No fact on the claim's job is open here.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)

set_option Elab.async false

@[expose] public section

/-- **At 87 the length is enough**: the scratch is borrowed, its lines `line`, its length `len`. RBX is `8 * len`, RSI
the words that the claim needs, R15 the pass, R12 the table. -/
structure Sized [Host] (k : Nat) {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (cell : BitVec 64)
    (line : BitVec 64 × Nat) (len : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 87)
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  frame : Frame y m0 cell st.data.dmem
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  enough : y.need ≤ 8 * len
  rbx : reg st.data .rbx = BitVec.ofNat 64 (8 * len)
  rsi : reg st.data .rsi = BitVec.ofNat 64 y.need
  r15 : reg st.data .r15 = y.pass
  r12 : reg st.data .r12 = y.ntt

/-- **Where the resize works**, from the memory `d`: `N` bytes of stack at the closure's entry, `S` for `memset`; the
cell and the lines off the stack and off each other; the GOT slot of `memset` in place, off all three. -/
structure ResizeAt [Kraken.Labels] (N S : Nat) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat)
    (d : DataMem) (Rd Wr : BitVec 64 → Prop) : Prop where
  stk : StackOk m0 N
  room : S + 512 ≤ N
  al : (rspOf m0).toNat % 16 = 8
  smap : ∀ q, scratchRet m0 N q → (d.get? q).isSome
  cmap : Mapped d cell scratchCellBytes
  cnw : NoWrap cell scratchCellBytes
  coff : ∀ q, InRange cell scratchCellBytes q → ¬ scratchRet m0 N q
  loff : ∀ q, InRange line.1 (lineBytes * line.2) q → ¬ scratchRet m0 N q ∧ ¬ InRange cell scratchCellBytes q
  got : WordAt d (gotAddr "memset") 8 (Kraken.label! "memset").toBitVec.toNat
  gnw : NoWrap (gotAddr "memset") 8
  goff : ∀ q, InRange (gotAddr "memset") 8 q → ¬ scratchRet m0 N q ∧ ¬ InRange cell scratchCellBytes q
  acc : ∀ q, scratchRet m0 N q ∨ InRange cell scratchCellBytes q ∨ InRange line.1 (lineBytes * line.2) q →
    Rd q ∧ Wr q
  gacc : ∀ q, InRange (gotAddr "memset") 8 q → Rd q

/-- **At 52**, with lines to add, in the memory `d`. -/
structure At52 [Host] (k : Nat) {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (cell : BitVec 64) (len : Nat)
    (d : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 52)
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  mem : ∀ q, st.data.dmem.get? q = d.get? q
  rcx : reg st.data .rcx = cell
  r12 : reg st.data .r12 = BitVec.ofNat 64 len
  rbx : reg st.data .rbx = BitVec.ofNat 64 ((y.need + 7) / 8)
  r13 : reg st.data .r13 = BitVec.ofNat 64 y.need
  r14 : reg st.data .r14 = BitVec.ofNat 64 len
  r15 : reg st.data .r15 = BitVec.ofNat 64 ((y.need + 7) / 8 - len)

/-- **At 71**: RDI is the last new line, R12 its index; the new lines but this one are zeroed. -/
structure At71 [Host] (k : Nat) {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (line : BitVec 64 × Nat) (S : Nat)
    (d : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 71)
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  rdi : reg st.data .rdi = line.1 + BitVec.ofNat 64 (64 * ((y.need + 7) / 8 - 1))
  r12 : reg st.data .r12 = BitVec.ofNat 64 ((y.need + 7) / 8 - 1)
  r13 : reg st.data .r13 = BitVec.ofNat 64 y.need
  kept : Kept d st.data.dmem
  same : SameOutside d st.data.dmem fun q =>
    InRange (fr m0 0 - BitVec.ofNat 64 S) (S + 8) q ∨ InRange line.1 (lineBytes * line.2) q

/-- The environment of `wC`: the frame and the cell, both read. -/
def envC (m0 : MachineData) (cell : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(fr m0 0, 520), (cell, scratchCellBytes)] with roRegions := [0, 1] }

/-- The environment of `wD`, with the GOT slot of `memset`. -/
def envD (m0 : MachineData) (cell : BitVec 64) (d : MachineData) (ret : BitVec 64) [Kraken.Labels] : Env :=
  { Env.ofMachine d [(fr m0 0, 520), (cell, scratchCellBytes), (gotAddr "memset", 8)] (ret := ret) with
    roRegions := [1, 2] }

/-- The environment of `wF`, with the last line at `a`. -/
def envF (m0 : MachineData) (cell a : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(fr m0 0, 520), (cell, scratchCellBytes), (a, 64)] with roRegions := [0] }

end

public section

/-- A byte of the lines is in the hands of the worker that holds them. -/
theorem lines_words {line : BitVec 64 × Nat} {tk : List (BitVec 64 × Nat)} (ht : tk = lineTok line) {q : BitVec 64}
    (hq : InRange line.1 (lineBytes * line.2) q) : InWords tk q := by
  have hp : 0 < line.2 := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hq
    exact Nat.not_lt_zero _ hq
  refine ⟨lineBlock line, ?_, hq⟩
  rw [ht]
  unfold lineTok
  rw [ite_eq_left hp]
  exact List.mem_singleton_self _

/-- Three regions apart from each other. -/
theorem wf3 {d : MachineData} {ret a b c : BitVec 64} {ro : List Nat} {na nb nc : Nat}
    (ha : Mapped d.dmem a na ∧ NoWrap a na) (hb : Mapped d.dmem b nb ∧ NoWrap b nb)
    (hc : Mapped d.dmem c nc ∧ NoWrap c nc) (hab : Apart a na b nb) (hac : Apart a na c nc) (hbc : Apart b nb c nc) :
    ({ Env.ofMachine d [(a, na), (b, nb), (c, nc)] (ret := ret) with roRegions := ro } : Env).WFRo := by
  refine Env.wf_of_ro ⟨ha, hb, hc, trivial⟩ fun r r' x x' n n' _ hne h1 h2 => ?_
  have hr : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
  have hr' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | (cases h1
       cases h2
       unfold Apart at hab hac hbc ⊢
       omega)

/-- A byte of a walk's memory that no write covers. -/
theorem keep_byte [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r : Nat}
    {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n)) {ws : List (Nat × Nat)}
    (hk : ProverX64V3Clmul.Runtime.keepsOff r n ws S.mem = true) {o : Nat} (ho : o < n)
    (hw : ∀ ab ∈ ws, ¬ (ab.1 ≤ o ∧ o < ab.2)) :
    m.dmem.get? (b + BitVec.ofNat 64 o) = env.mem0.get? (b + BitVec.ofNat 64 o) := by
  have e := hm.mem r b n hb o ho
  unfold memByte at e
  rw [ProverX64V3Clmul.Runtime.keepsOff_none hk ho hw] at e
  exact e

section
variable [Host] {k N S : Nat} {κ : SrcKind} {y : GJob κ} {m0 : MachineData} {cell : BitVec 64}
  {line : BitVec 64 × Nat} {len : Nat}
  {d : DataMem} {Rd Wr : BitVec 64 → Prop} {st : MachineState}

omit [Host] in
/-- The frame, as a region. -/
theorem frame_nw (h0 : StackOk m0 N) (hN : 512 ≤ N) : NoWrap (fr m0 0) 520 := by
  have hF := fr_toNat h0 hN (o := 0) (by decide)
  have h1 := h0.1
  have h2 := h0.2.1
  unfold NoWrap
  rw [hF]
  omega

omit [Host] in
theorem frame_in (h0 : StackOk m0 N) (hN : 512 ≤ N) {q : BitVec 64} (hq : InRange (fr m0 0) 520 q) :
    scratchRet m0 N q := by
  rw [← BarFix.at_off (fr m0 0) q, fr_add]
  exact fr_stk h0 hN (by
    have : (q - fr m0 0).toNat < 520 := hq
    omega)

omit [Host] in
/-- A region off the stack is apart from the frame. -/
theorem frame_apart (h0 : StackOk m0 N) (hN : 512 ≤ N) {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : ∀ q, InRange b n q → ¬ scratchRet m0 N q) : Apart (fr m0 0) 520 b n :=
  ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) hn fun _ hi hin =>
    h _ (ProverAsm.Runtime.inRange_ofLt hi) (frame_in h0 hN hin)

/-- **From the return of `do_reserve_and_handle`, or from 52, to 52.** -/
theorem to52 (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (C : ResizeAt N S m0 cell line st.data.dmem Rd Wr) (hrsp : rspOf st.data = fr m0 8) (hdf : st.data.df = false)
    (hF : Frame y m0 cell st.data.dmem) (hs : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len)
    (hpc : st.pc = Host.addrOf (k + 1608) ∨ (st.pc = Host.addrOf (k + 52) ∧ reg st.data .rcx = cell ∧
      reg st.data .r12 = BitVec.ofNat 64 len))
    (hbx : reg st.data .rbx = BitVec.ofNat 64 ((y.need + 7) / 8)) (h13 : reg st.data .r13 = BitVec.ofNat 64 y.need)
    (h14 : reg st.data .r14 = BitVec.ofNat 64 len) (h15 : reg st.data .r15 = BitVec.ofNat 64 ((y.need + 7) / 8 - len)) :
    Eventually (step1Acc Rd Wr Host.exe) (At52 k y m0 cell len st.data.dmem) st := by
  rcases hpc with hpc | ⟨hpc, hcx, h12⟩
  · have hN : 512 ≤ N := by have := C.room; omega
    have hwf : (envC m0 cell st.data).WFRo := by
      refine Env.wf_of_ro ⟨⟨fun i hi => C.smap _ (frame_in C.stk hN (ProverAsm.Runtime.inRange_ofLt hi)),
        frame_nw C.stk hN⟩, ⟨C.cmap, C.cnw⟩, trivial⟩ fun r r' b b' n n' hr hne h1 _ => ?_
      have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
      refine absurd ?_ hr
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    have h152 : (envC m0 cell st.data).load 0 152 8 = cell := by
      have e : (envC m0 cell st.data).load 0 152 8 = BitVec.ofNat 64 cell.toNat :=
        ProverX64V3Clmul.Trace.eval_load (by
          show WordAt st.data.dmem (fr m0 0 + BitVec.ofNat 64 152) 8 cell.toNat
          rw [fr_add]
          exact hF.words (152, cell) (by simp [bodyWords]))
      rw [e]
      exact ProverX64V3Clmul.Trace.ofNat_toNat' cell
    have hl : (envC m0 cell st.data).load 1 24 8 = BitVec.ofNat 64 len :=
      ProverX64V3Clmul.Trace.eval_load hs.2.2.2.1.1
    have hm0 : Match (envC m0 cell st.data) sC st.data := by
      refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
      · show reg st.data .rsp = fr m0 0 + BitVec.ofInt 64 8
        rw [show reg st.data .rsp = _ from hrsp]
        exact (fr_add m0 0 8).symm
      · show (envC m0 cell st.data).load 0 152 8 = cell + BitVec.ofInt 64 0
        rw [h152, ProverX64V3Clmul.Trace.add_ofInt_zero]
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := wC_regs
    refine walk_thenAcc hk wC hwf ⟨trivial, trivial⟩ (fun r b n hb i hi => ?_) (fun r b n hb hr i hi => ?_) hpc hm0
      ⟨?_, trivial⟩
    · rcases r with _ | _ | r
      · cases hb
        exact (C.acc _ (.inl (frame_in C.stk hN (ProverAsm.Runtime.inRange_ofLt hi)))).1
      · cases hb
        exact (C.acc _ (.inr (.inl (ProverAsm.Runtime.inRange_ofLt hi)))).1
      · simp [envC, Env.ofMachine] at hb
    · rcases r with _ | _ | r
      · exact absurd List.mem_cons_self hr
      · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hr
      · simp [envC, Env.ofMachine] at hb
    · rintro s ⟨hm, -, hpc'⟩
      exact .done _ ⟨hpc', (hm.regs .rsp _ g1).trans (fr_add m0 0 8), hm.df.trans hdf,
        fun q => ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf g8 fun r hr => absurd hr List.not_mem_nil,
        (hm.regs .rcx _ g2).trans h152, (hm.regs .r12 _ g3).trans hl, (hm.regs .rbx _ g4).trans hbx,
        (hm.regs .r13 _ g5).trans h13, (hm.regs .r14 _ g6).trans h14, (hm.regs .r15 _ g7).trans h15⟩
  · exact .done _ ⟨hpc, hrsp, hdf, fun _ => rfl, hcx, h12, hbx, h13, h14, h15⟩

/-- **After `memset`**, to the last new line. -/
theorem last_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hpc : st.pc = Host.addrOf (k + 65)) {n : Nat} (h1 : len < n) (hn : n ≤ 2 ^ 58)
    (hbp : reg st.data .rbp = line.1) (h12 : reg st.data .r12 = BitVec.ofNat 64 len)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 (n - len)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s => s.pc = Host.addrOf (k + 71) ∧ rspOf s.data = rspOf st.data ∧
      s.data.df = st.data.df ∧ (∀ q, s.data.dmem.get? q = st.data.dmem.get? q) ∧
      reg s.data .rdi = line.1 + BitVec.ofNat 64 (64 * (n - 1)) ∧ reg s.data .r12 = BitVec.ofNat 64 (n - 1) ∧
      reg s.data .r13 = reg st.data .r13) st := by
  let env : Env := { Env.ofMachine st.data [] with roRegions := [] }
  have hwf : env.WFRo := Env.wf_of_ro trivial fun r _ _ _ _ _ _ _ hr _ => by simp [env, Env.ofMachine] at hr
  have hm0 : Match env sE st.data := match_ofMachine_ro trivial trivial trivial trivial trivial
  obtain ⟨g1, g2, g3, g4, g5⟩ := wE_regs
  have hsum : (Sym.bin .add .W64 (.reg .r12) (.reg .r15)).eval env = BitVec.ofNat 64 n := by
    show BinOp.apply .add .W64 (reg st.data .r12) (reg st.data .r15) = _
    rw [ProverX64V3Clmul.Trace.add_apply, h12, h15, ← BitVec.ofNat_add, show len + (n - len) = n by omega]
  refine walk_thenAcc hk wE hwf ⟨trivial, trivial⟩ (fun r b n hb => ?_) (fun r b n hb => ?_) hpc hm0 ⟨?_, trivial⟩
  · simp [env, Env.ofMachine] at hb
  · simp [env, Env.ofMachine] at hb
  · rintro s ⟨hm, -, hpc'⟩
    refine .done _ ⟨hpc', hm.regs .rsp _ g1, hm.df, fun q => ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf g5
      fun r hr => absurd hr List.not_mem_nil, (hm.regs .rdi _ g2).trans ?_, (hm.regs .r12 _ g3).trans ?_,
      hm.regs .r13 _ g4⟩
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551552) (BinOp.apply .add .W64
        ((Sym.bin .shl .W64 (.bin .add .W64 (.reg .r12) (.reg .r15)) (.lit 6)).eval env) (reg st.data .rbp)) = _
      rw [ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_apply,
        ProverX64V3Clmul.Ntt.Transpose.shl6_eval hsum, hbp, BitVec.add_comm (BitVec.ofNat 64 (64 * n)),
        show 64 * n = 64 * (n - 1) + 64 by omega, BitVec.ofNat_add, ProverX64V3Clmul.Ntt.Transpose.m64_add]
    · show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (reg st.data .r15) (reg st.data .r12)) (BitVec.ofNat 64 1) = _
      rw [ProverX64V3Clmul.Trace.add_apply, h12, h15, ← BitVec.ofNat_add, show n - len + len = n by omega]
      simp only [BinOp.apply, low_W64, ext_W64]
      change BitVec.ofNat 64 n - BitVec.ofNat 64 1 = _
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega

/-- **From 52 to the last new line**: `memset` zeroes the new lines before it. -/
theorem zero_run {rt : Runtime} (hS : rt.budget ≤ S)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (C : ResizeAt N S m0 cell line d Rd Wr) (hs : ScratchF d cell line (2 ^ 64 - 1) len) (hlt : len < (y.need + 7) / 8)
    (hcap : (y.need + 7) / 8 ≤ line.2) (hmax : (y.need + 7) / 8 ≤ 2 ^ 58) (A : At52 k y m0 cell len d st) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (At71 k y m0 line S d) st := by
  have hroom := C.room
  have hN : 512 ≤ N := by omega
  have h01 := C.stk.1
  have h02 := C.stk.2.1
  have hlnw : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := hs.2.2.2.2.2.2.1
  have hlmap : Mapped d line.1 (64 * line.2) := hs.2.2.2.2.2.2.2.1
  -- memory is `d`
  have md : ∀ {a : BitVec 64} {n : Nat}, Mapped d a n → Mapped st.data.dmem a n := fun h i hi => by
    rw [A.mem]
    exact h i hi
  have hwf : (envD m0 cell st.data (Host.addrOf (k + 65)).toBitVec).WFRo := by
    refine wf3 ⟨fun i hi => ?_, frame_nw C.stk hN⟩ ⟨md C.cmap, C.cnw⟩ ⟨md C.got.1, C.gnw⟩
      (frame_apart C.stk hN (by decide) C.coff) (frame_apart C.stk hN (by decide) fun q hq => (C.goff q hq).1)
      (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin =>
        (C.goff _ (ProverAsm.Runtime.inRange_ofLt hi)).2 hin)
    rw [A.mem]
    exact C.smap _ (frame_in C.stk hN (ProverAsm.Runtime.inRange_ofLt hi))
  have hm0 : Match (envD m0 cell st.data (Host.addrOf (k + 65)).toBitVec) sD st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    · show reg st.data .rsp = fr m0 0 + BitVec.ofInt 64 8
      rw [show reg st.data .rsp = _ from A.rsp]
      exact (fr_add m0 0 8).symm
    · show reg st.data .rcx = cell + BitVec.ofInt 64 0
      rw [A.rcx, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have hptr : (envD m0 cell st.data (Host.addrOf (k + 65)).toBitVec).load 1 16 8 = line.1 := by
    have e : (envD m0 cell st.data (Host.addrOf (k + 65)).toBitVec).load 1 16 8 = BitVec.ofNat 64 line.1.toNat :=
      ProverX64V3Clmul.Trace.eval_load (hs.2.2.1.of_agree fun i _ => A.mem _)
    rw [e]
    exact ProverX64V3Clmul.Trace.ofNat_toNat' _
  have hgot : (envD m0 cell st.data (Host.addrOf (k + 65)).toBitVec).load 2 0 8 =
      (Kraken.label! "memset").toBitVec := by
    have e : (envD m0 cell st.data (Host.addrOf (k + 65)).toBitVec).load 2 0 8 =
        BitVec.ofNat 64 (Kraken.label! "memset").toBitVec.toNat := ProverX64V3Clmul.Trace.eval_load (by
      show WordAt st.data.dmem (gotAddr "memset" + BitVec.ofNat 64 0) 8 _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact C.got.of_agree fun i _ => A.mem _)
    rw [e]
    exact ProverX64V3Clmul.Trace.ofNat_toNat' _
  have hnew : newS.eval (envD m0 cell st.data (Host.addrOf (k + 65)).toBitVec) =
      line.1 + BitVec.ofNat 64 (64 * len) := by
    show BinOp.apply .add .W64 ((envD m0 cell st.data (Host.addrOf (k + 65)).toBitVec).load 1 16 8)
      ((Sym.bin .shl .W64 (.reg .r12) (.lit 6)).eval (envD m0 cell st.data (Host.addrOf (k + 65)).toBitVec)) = _
    have h12 : (Sym.reg .r12).eval (envD m0 cell st.data (Host.addrOf (k + 65)).toBitVec) = BitVec.ofNat 64 len := A.r12
    rw [ProverX64V3Clmul.Trace.add_apply, hptr, ProverX64V3Clmul.Ntt.Transpose.shl6_eval h12]
  obtain ⟨p1, p2, p3, p4, p5⟩ := wD_one
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := wD_call
  have h15 : (reg st.data .r15).toNat = (y.need + 7) / 8 - len := by
    rw [A.r15, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hcond : ∀ b : Bool, (SBool.cmp .ult .W64 (.reg .r15) (.lit 2)).eval
      (envD m0 cell st.data (Host.addrOf (k + 65)).toBitVec) = b → b = decide ((y.need + 7) / 8 - len < 2) := by
    rintro b rfl
    show (low .W64 (reg st.data .r15)).ult (low .W64 (BitVec.ofNat 64 2)) = _
    rw [low_W64, low_W64]
    show decide ((reg st.data .r15).toNat < (BitVec.ofNat 64 2).toNat) = _
    rw [h15, show (BitVec.ofNat 64 2).toNat = 2 from rfl]
  have hrd : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (envD m0 cell st.data (Host.addrOf (k + 65)).toBitVec).regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i) := fun r b n hb i hi => by
    rcases r with _ | _ | _ | r
    · cases hb
      exact (C.acc _ (.inl (frame_in C.stk hN (ProverAsm.Runtime.inRange_ofLt hi)))).1
    · cases hb
      exact (C.acc _ (.inr (.inl (ProverAsm.Runtime.inRange_ofLt hi)))).1
    · cases hb
      exact C.gacc _ (ProverAsm.Runtime.inRange_ofLt hi)
    · simp [envD, Env.ofMachine] at hb
  have hwr : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (envD m0 cell st.data (Host.addrOf (k + 65)).toBitVec).regions[r]? = some (b, n) →
      r ∉ (envD m0 cell st.data (Host.addrOf (k + 65)).toBitVec).roRegions → ∀ i < n,
      Wr (b + BitVec.ofNat 64 i) := fun r b n hb hr i hi => by
    rcases r with _ | _ | _ | r
    · cases hb
      exact (C.acc _ (.inl (frame_in C.stk hN (ProverAsm.Runtime.inRange_ofLt hi)))).2
    · exact absurd List.mem_cons_self hr
    · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hr
    · simp [envD, Env.ofMachine] at hb
  -- the two ends of the walk
  have hrun : Eventually (step1Acc Rd Wr Host.exe) (fun s => At71 k y m0 line S d s ∨
      (2 ≤ (y.need + 7) / 8 - len ∧ Match (envD m0 cell st.data (Host.addrOf (k + 65)).toBitVec) wD.S1 s.data ∧
        s.pc = Kraken.label! "memset" ∧ retOf s.data = Host.addrOf (k + 65))) st := by
    refine walk_thenAcc hk wD hwf ⟨trivial, rfl, trivial⟩ hrd hwr A.pc hm0 ⟨?_, ?_, trivial⟩
    · rintro s ⟨hm, hc, hpc⟩
      have h2 := hcond _ hc.1
      have h2 : (y.need + 7) / 8 - len < 2 := of_decide_eq_true h2.symm
      have hsm : ∀ q, s.data.dmem.get? q = st.data.dmem.get? q := fun q =>
        ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf p5 fun r hr => absurd hr List.not_mem_nil
      have e : len = (y.need + 7) / 8 - 1 := by omega
      refine .done _ (.inl ⟨hpc, (hm.regs .rsp _ p1).trans (fr_add m0 0 8), hm.df.trans A.df, ?_, ?_,
        (hm.regs .r13 _ p4).trans A.r13, fun q hq => ?_, fun q _ => (hsm q).trans (A.mem q)⟩)
      · rw [← e]
        exact (hm.regs .rdi _ p2).trans hnew
      · rw [← e]
        exact (hm.regs .r12 _ p3).trans A.r12
      · rw [hsm, A.mem]
        exact hq
    · rintro s ⟨hm, hc, hpc⟩
      have h2 := hcond _ hc.1
      have h2 : ¬ (y.need + 7) / 8 - len < 2 := of_decide_eq_false h2.symm
      refine .done _ (.inr ⟨by omega, hm, ?_, hpc.2⟩)
      have e : s.pc = Int64.ofBitVec ((envD m0 cell st.data (Host.addrOf (k + 65)).toBitVec).load 2 0 8) := hpc.1
      rw [e, hgot]
      exact Int64.ofBitVec_toBitVec _
  refine (toRun hrun).bindR fun s1 h => ?_
  rcases h with h | ⟨h2, hm, hpc1, hret⟩
  · exact .done _ h
  -- `memset`
  have hsp : rspOf s1.data = fr m0 0 := (hm.regs .rsp _ c1).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _)
  have hdi : reg s1.data .rdi = line.1 + BitVec.ofNat 64 (64 * len) := (hm.regs .rdi _ c2).trans hnew
  have hdx : (reg s1.data .rdx).toNat = 64 * ((y.need + 7) / 8 - len - 1) := by
    have hv : (Sym.bin .add .W64 (.un .not .W64 (.reg .r14)) (.reg .rbx)).eval
        (envD m0 cell st.data (Host.addrOf (k + 65)).toBitVec) = BitVec.ofNat 64 ((y.need + 7) / 8 - len - 1) := by
      show BinOp.apply .add .W64 (UnOp.apply .not .W64 (reg st.data .r14)) (reg st.data .rbx) = _
      rw [ProverX64V3Clmul.Trace.add_apply, A.r14, A.rbx]
      simp only [UnOp.apply, low_W64, ext_W64]
      exact ProverX64V3Clmul.Ntt.Transpose.not_add_ofNat hlt (by omega)
    rw [show reg s1.data .rdx = _ from hm.regs .rdx _ c3]
    show ((Sym.bin .shl .W64 (.bin .add .W64 (.un .not .W64 (.reg .r14)) (.reg .rbx)) (.lit 6)).eval _).toNat = _
    rw [ProverX64V3Clmul.Ntt.Transpose.shl6_eval hv, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hk1 : Kept d s1.data.dmem := fun q hq => hm.kept_ro hwf q (by
    show (st.data.dmem.get? q).isSome
    rw [A.mem]
    exact hq)
  -- the callee's stack is on the claim's
  have hF0 := fr_toNat C.stk hN (o := 0) (by decide)
  have eS : (fr m0 0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - 512 - S := by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), hF0]
    omega
  have hstk : ∀ q, InRange (fr m0 0 - BitVec.ofNat 64 S) (S + 8) q → scratchRet m0 N q := fun q hq => by
    have e0 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := N) h01
    unfold scratchRet
    rw [NativeRustcX64.Sym.inRange_iff (by rw [eS]; omega), eS] at hq
    rw [NativeRustcX64.Sym.inRange_iff (by rw [e0]; omega), e0]
    omega
  have hstkS : ∀ q, scratchRet s1.data S q → InRange (fr m0 0 - BitVec.ofNat 64 S) (S + 8) q := fun q hq => by
    unfold scratchRet at hq
    rwa [hsp] at hq
  have hsok : StackOk s1.data S := by
    refine ⟨by rw [hsp, hF0]; omega, by rw [hsp, hF0]; omega, fun i hi => hk1 _ (C.smap _ (hstk _ ?_))⟩
    rw [hsp]
    exact ProverAsm.Runtime.inRange_ofLt hi
  -- the zeroed bytes are lines
  have hz : ∀ q, InRange (line.1 + BitVec.ofNat 64 (64 * len)) (64 * ((y.need + 7) / 8 - len - 1)) q →
      InRange line.1 (lineBytes * line.2) q := fun q hq => by
    rw [← BarFix.at_off (line.1 + BitVec.ofNat 64 (64 * len)) q, ProverAsm.Runtime.add_ofNat_add]
    refine ProverAsm.Runtime.inRange_ofLt ?_
    have : (q - (line.1 + BitVec.ofNat 64 (64 * len))).toNat < 64 * ((y.need + 7) / 8 - len - 1) := hq
    unfold lineBytes
    omega
  have hpre : MemsetPre s1.data ∧ StackOk s1.data S ∧ CallRule s1.data ∧ (∀ q, scratchRet s1.data S q → Rd q) ∧
      ∀ q, InRange (reg s1.data .rdi) (reg s1.data .rdx).toNat q ∨ scratchRet s1.data S q → Wr q := by
    refine ⟨⟨ProverX64V3Clmul.Runtime.StackOk.mono hsok (Nat.zero_le _), ?_, ?_, ?_⟩, hsok, .of_sub C.al (hsp.trans (fr_zero m0)) (by decide) (hm.df.trans A.df),
      fun q hq => (C.acc q (.inl (hstk q (hstkS q hq)))).1, fun q hq => ?_⟩
    · show Mapped s1.data.dmem (reg s1.data .rdi) (reg s1.data .rdx).toNat
      rw [hdi, hdx]
      intro i hi
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact hk1 _ (hlmap _ (by omega))
    · show NoWrap (reg s1.data .rdi) (reg s1.data .rdx).toNat
      rw [hdi, hdx]
      unfold NoWrap
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · show Apart (reg s1.data .rdi) (reg s1.data .rdx).toNat (rspOf s1.data) 8
      rw [hdi, hdx, hsp]
      refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by omega) (by decide) fun i hi hin => ?_
      refine (C.loff _ (hz _ hin)).1 ?_
      rw [fr_add]
      exact fr_stk C.stk hN (by omega)
    · rcases hq with hq | hq
      · rw [hdi, hdx] at hq
        exact (C.acc q (.inr (.inr (hz q hq)))).2
      · exact (C.acc q (.inl (hstk q (hstkS q hq)))).2
  have hcall := X64.memsetR_claim (Rd := Rd) (Wr := Wr) hS s1.data hpre
  have es : (⟨s1.data, Kraken.label! "memset"⟩ : MachineState) = s1 := by
    show _ = (⟨s1.data, s1.pc⟩ : MachineState)
    rw [hpc1]
  rw [es] at hcall
  refine Eventually.bindR hcall fun s2 h => ?_
  obtain ⟨hpc2, hsp2, ⟨⟨⟨dm, ⟨-, -, hso, hsaved⟩, hsc⟩, hkept⟩, hdf2⟩⟩ := h
  have hreg : ∀ g, calleeSaved g = true → reg s2.data g = reg s1.data g := fun g hg => hsaved.1 g hg
  refine (toRun (last_run (Rd := Rd) (Wr := Wr) (line := line) hk (hpc2.trans hret) hlt (by omega)
    ((hreg .rbp rfl).trans ((hm.regs .rbp _ c4).trans hptr)) ((hreg .r12 rfl).trans ((hm.regs .r12 _ c5).trans A.r12))
    ((hreg .r15 rfl).trans ((hm.regs .r15 _ c7).trans A.r15)))).monoR ?_
  rintro s ⟨t1, t2, t3, t4, t5, t6, t7⟩
  refine ⟨t1, ?_, t3.trans hdf2, t5, t6, t7.trans ((hreg .r13 rfl).trans ((hm.regs .r13 _ c6).trans A.r13)),
    fun q hq => ?_, fun q hq => ?_⟩
  · rw [t2, hsp2, hsp]
    exact fr_add m0 0 8
  · rw [t4]
    exact hkept q (hk1 q hq)
  · -- the return address, `memset`'s stack, the new lines
    have hb0 : (envD m0 cell st.data (Host.addrOf (k + 65)).toBitVec).regions[0]? = some (fr m0 0, 520) := rfl
    have e1 : s1.data.dmem.get? q = st.data.dmem.get? q := by
      by_cases hin : InRange (fr m0 0) 520 q
      · rw [← BarFix.at_off (fr m0 0) q]
        refine keep_byte hm hb0 c9 hin ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro ab rfl
        simp only
        intro h8
        refine hq (.inl ?_)
        rw [NativeRustcX64.Sym.inRange_iff (by rw [eS]; omega), eS]
        have e : q.toNat = (rspOf m0).toNat - 512 + (q - fr m0 0).toNat := by
          have hlt : (q - fr m0 0).toNat < 520 := hin
          have e := fr_toNat C.stk hN hlt
          rwa [← Nat.zero_add (q - fr m0 0).toNat, ← fr_add, Nat.zero_add, BarFix.at_off] at e
        omega
      · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf c8 fun r hr b sz hb hin' => ?_
        obtain rfl := List.mem_singleton.mp hr
        rw [hb0] at hb
        cases hb
        exact hin hin'
    rw [hdi, hdx] at hso
    have e2 : s2.data.dmem.get? q = s1.data.dmem.get? q :=
      (hsc q fun h' => hq (.inl (hstkS q (BarFix.toRet h')))).trans (hso q fun h' => hq (.inr (hz q h')))
    rw [t4, e2, e1, A.mem]

/-- **From 71 to 87**: the last new line zeroed, the new length in the cell. -/
theorem len_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (C : ResizeAt N S m0 cell line d Rd Wr) (hF : Frame y m0 cell d) (hs : ScratchF d cell line (2 ^ 64 - 1) len)
    (hpos : 0 < (y.need + 7) / 8) (hcap : (y.need + 7) / 8 ≤ line.2) (A : At71 k y m0 line S d st) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s => Kept d s.data.dmem ∧ SameOutside d s.data.dmem (fun q =>
        InRange (fr m0 0 - BitVec.ofNat 64 S) (S + 8) q ∨ InRange line.1 (lineBytes * line.2) q ∨
          InRange cell scratchCellBytes q) ∧ Sized k y m0 cell line ((y.need + 7) / 8) s) st := by
  have hroom := C.room
  have hN : 512 ≤ N := by omega
  have h01 := C.stk.1
  have h02 := C.stk.2.1
  have hal : line.1.toNat % 64 = 0 := hs.2.2.2.2.2.1
  have hlnw : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := hs.2.2.2.2.2.2.1
  have hlmap : Mapped d line.1 (64 * line.2) := hs.2.2.2.2.2.2.2.1
  -- the last line is one of the lines
  have hlast : ∀ q, InRange (line.1 + BitVec.ofNat 64 (64 * ((y.need + 7) / 8 - 1))) 64 q →
      InRange line.1 (lineBytes * line.2) q := fun q hq => by
    rw [← BarFix.at_off (line.1 + BitVec.ofNat 64 (64 * ((y.need + 7) / 8 - 1))) q, ProverAsm.Runtime.add_ofNat_add]
    refine ProverAsm.Runtime.inRange_ofLt ?_
    have : (q - (line.1 + BitVec.ofNat 64 (64 * ((y.need + 7) / 8 - 1)))).toNat < 64 := hq
    unfold lineBytes
    omega
  have hat : (line.1 + BitVec.ofNat 64 (64 * ((y.need + 7) / 8 - 1))).toNat =
      line.1.toNat + 64 * ((y.need + 7) / 8 - 1) :=
    toNat_add_ofNat _ _ (by omega)
  have hwf : (envF m0 cell (line.1 + BitVec.ofNat 64 (64 * ((y.need + 7) / 8 - 1))) st.data).WFRo := by
    refine wf3 ⟨fun i hi => A.kept _ (C.smap _ (frame_in C.stk hN (ProverAsm.Runtime.inRange_ofLt hi))),
      frame_nw C.stk hN⟩ ⟨fun i hi => A.kept _ (C.cmap i hi), C.cnw⟩ ⟨fun i hi => A.kept _ ?_, ?_⟩
      (frame_apart C.stk hN (by decide) C.coff)
      (frame_apart C.stk hN (by decide) fun q hq => (C.loff q (hlast q hq)).1)
      (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin =>
        (C.loff _ (hlast _ (ProverAsm.Runtime.inRange_ofLt hi))).2 hin)
    · rw [ProverAsm.Runtime.add_ofNat_add]
      exact hlmap _ (by omega)
    · unfold NoWrap
      rw [hat]
      omega
  -- the frame above the return address, and the cell, are as in `d`
  have hF0 := fr_toNat C.stk hN (o := 0) (by decide)
  have eS : (fr m0 0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - 512 - S := by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), hF0]
    omega
  have hfr : ∀ o, 8 ≤ o → o < 520 → st.data.dmem.get? (fr m0 o) = d.get? (fr m0 o) := fun o h8 ho => by
    refine A.same _ fun h => ?_
    rcases h with h | h
    · rw [NativeRustcX64.Sym.inRange_iff (by rw [eS]; omega), eS, fr_toNat C.stk hN ho] at h
      omega
    · exact (C.loff _ h).1 (fr_stk C.stk hN ho)
  have hstk : ∀ q, InRange (fr m0 0 - BitVec.ofNat 64 S) (S + 8) q → scratchRet m0 N q := fun q hq => by
    have e0 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := N) h01
    unfold scratchRet
    rw [NativeRustcX64.Sym.inRange_iff (by rw [eS]; omega), eS] at hq
    rw [NativeRustcX64.Sym.inRange_iff (by rw [e0]; omega), e0]
    omega
  have hcl : ∀ q, InRange cell scratchCellBytes q → st.data.dmem.get? q = d.get? q := fun q hq =>
    A.same q fun h => h.elim (fun h => C.coff q hq (hstk q h)) fun h => (C.loff q h).2 hq
  have hF1 : Frame y m0 cell st.data.dmem := hF.move fun o h32 ho => hfr o (by omega) ho
  have word : ∀ w ∈ bodyWords y m0 cell,
      (envF m0 cell (line.1 + BitVec.ofNat 64 (64 * ((y.need + 7) / 8 - 1))) st.data).load 0 w.1 8 = w.2 :=
    fun w hw => by
    have e : (envF m0 cell (line.1 + BitVec.ofNat 64 (64 * ((y.need + 7) / 8 - 1))) st.data).load 0 w.1 8 =
        BitVec.ofNat 64 w.2.toNat := ProverX64V3Clmul.Trace.eval_load (by
      show WordAt st.data.dmem (fr m0 0 + BitVec.ofNat 64 w.1) 8 w.2.toNat
      rw [fr_add, Nat.zero_add]
      exact hF1.words w hw)
    rw [e]
    exact ProverX64V3Clmul.Trace.ofNat_toNat' _
  have hm0 : Match (envF m0 cell (line.1 + BitVec.ofNat 64 (64 * ((y.need + 7) / 8 - 1))) st.data) sF st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial ⟨?_, trivial⟩ ⟨?_, trivial⟩
    · show reg st.data .rsp = fr m0 0 + BitVec.ofInt 64 8
      rw [show reg st.data .rsp = _ from A.rsp]
      exact (fr_add m0 0 8).symm
    · show reg st.data .rdi = line.1 + BitVec.ofNat 64 (64 * ((y.need + 7) / 8 - 1)) + BitVec.ofInt 64 0
      rw [A.rdi, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · show (BinOp.apply .and .W64 (line.1 + BitVec.ofNat 64 (64 * ((y.need + 7) / 8 - 1)) + BitVec.ofInt 64 0)
        (BitVec.ofNat 64 31)).toNat < 1
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      have h32 : (line.1 + BitVec.ofNat 64 (64 * ((y.need + 7) / 8 - 1))).toNat % 32 = 0 := by
        rw [hat]
        omega
      rw [ProverX64V3Clmul.Ntt.Transpose.and31 h32]
      exact Nat.one_pos
    · show (envF m0 cell (line.1 + BitVec.ofNat 64 (64 * ((y.need + 7) / 8 - 1))) st.data).load 0 152 8 =
        cell + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact word (152, cell) (by simp [bodyWords])
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := wF_regs
  have hb1 : (envF m0 cell (line.1 + BitVec.ofNat 64 (64 * ((y.need + 7) / 8 - 1))) st.data).regions[1]? =
      some (cell, scratchCellBytes) := rfl
  have hinc : incS.eval (envF m0 cell (line.1 + BitVec.ofNat 64 (64 * ((y.need + 7) / 8 - 1))) st.data) =
      BitVec.ofNat 64 ((y.need + 7) / 8) := by
    show BinOp.apply .add .W64 (reg st.data .r12) (BitVec.ofNat 64 1) = _
    rw [ProverX64V3Clmul.Trace.add_apply, A.r12, ← BitVec.ofNat_add,
      show (y.need + 7) / 8 - 1 + 1 = (y.need + 7) / 8 by omega]
  refine walk_thenAcc hk wF hwf ⟨trivial, trivial⟩ (fun r b n hb i hi => ?_) (fun r b n hb hr i hi => ?_) A.pc hm0
    ⟨?_, trivial⟩
  · rcases r with _ | _ | _ | r
    · cases hb
      exact (C.acc _ (.inl (frame_in C.stk hN (ProverAsm.Runtime.inRange_ofLt hi)))).1
    · cases hb
      exact (C.acc _ (.inr (.inl (ProverAsm.Runtime.inRange_ofLt hi)))).1
    · cases hb
      exact (C.acc _ (.inr (.inr (hlast _ (ProverAsm.Runtime.inRange_ofLt hi))))).1
    · simp [envF, Env.ofMachine] at hb
  · rcases r with _ | _ | _ | r
    · exact absurd List.mem_cons_self hr
    · cases hb
      exact (C.acc _ (.inr (.inl (ProverAsm.Runtime.inRange_ofLt hi)))).2
    · cases hb
      exact (C.acc _ (.inr (.inr (hlast _ (ProverAsm.Runtime.inRange_ofLt hi))))).2
    · simp [envF, Env.ofMachine] at hb
  · rintro s ⟨hm, -, hpc⟩
    have hkept : Kept st.data.dmem s.data.dmem := hm.kept_ro hwf
    have hsame : SameOutside st.data.dmem s.data.dmem fun q =>
        InRange cell scratchCellBytes q ∨ InRange line.1 (lineBytes * line.2) q := fun q hq => by
      refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf g6 fun r hr b sz hb hin => hq ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · cases hb
        exact .inl hin
      · cases hb
        exact .inr (hlast q hin)
    have hlenw : WordAt s.data.dmem (cell + 24#64) 8 ((y.need + 7) / 8) := by
      have e := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
        (hm.bytesAt_write hb1 (o := 24) (by decide) (ProverX64V3Clmul.Runtime.wroteAt_get g8))
      rwa [hinc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (y.need + 7) / 8 < 2 ^ 64 by omega)] at e
    have hs1 : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len :=
      scratchF_congr hs hcl fun i hi => A.kept _ (hlmap i hi)
    have hscr : ScratchF s.data.dmem cell line (2 ^ 64 - 1) ((y.need + 7) / 8) :=
      hs1.setLen hkept (R := fun q => s.data.dmem.get? q ≠ st.data.dmem.get? q)
        (fun q hq => Classical.not_not.mp hq) (fun i hi ho hne => hne (keep_byte hm hb1 g7 hi (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro ab rfl
          simp only
          omega))) hlenw hcap
    refine .done _ ⟨fun q hq => hkept q (A.kept q hq), fun q hq => ?_, hpc, (hm.regs .rsp _ g1).trans (fr_add m0 0 8),
      hm.df.trans A.df, hF1.move fun o _ ho => hsame _ fun h => ?_, hscr, by omega, (hm.regs .rbx _ g2).trans
      (ProverX64V3Clmul.Ntt.Transpose.shl3_eval hinc), (hm.regs .rsi _ g3).trans A.r13,
      (hm.regs .r15 _ g4).trans (word (32, y.pass) (by simp [bodyWords])),
      (hm.regs .r12 _ g5).trans (word (168, y.ntt) (by simp [bodyWords]))⟩
    · exact (hsame q fun h => hq (.inr h.symm)).trans (A.same q fun h => hq (h.imp_right .inl))
    · exact h.elim (fun h => C.coff _ h (fr_stk C.stk hN ho)) fun h => (C.loff _ h).1 (fr_stk C.stk hN ho)

end

section
variable [Host] {k : Nat} {D : Disp} {κ : SrcKind} {y : GJob κ} {c : Claim} {m0 : MachineData} {γ : Ghost}

/-- **Where the resize works**, from what `LocalJob.walk` gives. -/
theorem ResizeAt.of (h : Site D y) (hG : GrowOk D y) (hco : ClaimOf D.T D.job.tasks c) {st : MachineState}
    (S : Still D y c m0 st.data.dmem) {line : BitVec 64 × Nat} {len : Nat}
    (hs : ScratchF st.data.dmem (cellOf D c) line (2 ^ 64 - 1) len) (ht : γ.tok c.worker = lineTok line)
    (hg : GhostOk D.rt D.T γ st.data.dmem) (hpl : Solid D γ st.data.dmem)
    (hh : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) :
    ResizeAt D.S D.rt.budget m0 (cellOf D c) line st.data.dmem (jRd D True (fun _ => y.R) y.W c m0 γ)
      (jWr D True y.W c m0 γ) := by
  have hO := h.ok
  have hroom := hG.room
  have hff : ∀ q, jWr D True y.W c m0 γ q → ¬ D.Id q ∧ (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧
    GotApart q 1 := fun q hq => foot_facts hO (h.footOk hG hh) hco S.stk hg hpl hq
  have hl : ∀ q, InRange line.1 (lineBytes * line.2) q → InWords (γ.tok c.worker) q := fun q hq => lines_words ht hq
  have hm : "memset" ∈ runtimeSyms := by decide
  obtain ⟨g1, g2, -⟩ := hg.1.2.2.1 _ hm
  -- a byte of the footprint is in no GOT slot
  have hgo : ∀ q, InRange (gotAddr "memset") 8 q → ¬ jWr D True y.W c m0 γ q := fun q hq hj => by
    refine (hff q hj).2.2.2 _ hm _ hq ?_
    rw [BarFix.at_off]
    exact BarFix.self q
  have hloc : ∀ q, scratchRet m0 D.S q → D.Local q := fun q hq => LocalJob.scratch_local S.stk hco hq
  exact ⟨S.pre.2.2.2.1, by omega, S.pre.2.2.2.2.1, fun q hq => (hff q (.inr (.inl hq))).2.1, hs.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2, fun q hq hq' => hO.cell_loc hco.2.2 hq (hloc q hq'),
    fun q hq => ⟨fun hq' => hO.loc_src (hloc q hq') (src_iff.2 (hh q (hl q hq))),
      fun hq' => hO.cell_src hco.2.2 hq' (src_iff.2 (hh q (hl q hq)))⟩, g1, g2,
    fun q hq => ⟨fun h' => hgo q hq (.inr (.inl h')), fun h' => hgo q hq (.inr (.inr (.inl ⟨trivial, h'⟩)))⟩,
    fun q hq => by
      have hj : jWr D True y.W c m0 γ q := hq.elim (fun h' => .inr (.inl h')) fun hq => hq.elim
        (fun h' => .inr (.inr (.inl ⟨trivial, h'⟩))) fun h' => by
          obtain ⟨b, hb, hin⟩ := hl q h'
          exact .inr (.inr (.inr ⟨b, hb, .inl trivial, hin⟩))
      exact ⟨.inr (.inr hj), hj⟩,
    fun q hq => .inl (.inr ⟨"memset", by decide, hq⟩)⟩

/-- **The resize**: from the lines ready to directive 87 with a length that is enough. -/
theorem resize_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (h : Site D y)
    (hG : GrowOk D y) (hco : ClaimOf D.T D.job.tasks c) {st : MachineState} (S : Still D y c m0 st.data.dmem)
    {line : BitVec 64 × Nat} {len : Nat} (R : Ready k y m0 (cellOf D c) line len st)
    (ht : γ.tok c.worker = lineTok line) (hg : GhostOk D.rt D.T γ st.data.dmem) (hpl : Solid D γ st.data.dmem)
    (hh : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) :
    Eventually (RunStepIn Host.exe D.rt.loose (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
      (fun s => Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (jWr D True y.W c m0 γ) ∧
        Still D y c m0 s.data.dmem ∧ ∃ len, Sized k y m0 (cellOf D c) line len s) st := by
  have C := ResizeAt.of h hG hco S R.scr ht hg hpl hh
  have nmax := hG.fits
  rcases R.place with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · exact .done _ ⟨fun _ h' => h', fun _ _ => rfl, S, len, h1, R.rsp, R.df, R.frame, R.scr, h2, h3, h4, h5, h6⟩
  · refine (toRun (to52 hk C R.rsp R.df R.frame R.scr h1 h4 h5 h6 h7)).bindR fun s1 A => ?_
    refine (zero_run (Nat.le_refl _) hk C R.scr (by omega) h3 (by omega) A).bindR fun s2 B => ?_
    refine (toRun (len_run hk C R.frame R.scr (by omega) h3 B)).monoR ?_
    rintro s ⟨t1, t2, t3⟩
    have hroom := C.room
    have h0 := C.stk
    have hlow : ∀ q, InRange (fr m0 0 - BitVec.ofNat 64 D.rt.budget) (D.rt.budget + 8) q → scratchRet m0 D.S q := by
      intro q hq
      have h01 := h0.1
      have h02 := h0.2.1
      have hF0 := fr_toNat h0 (by omega) (o := 0) (by decide)
      have eS : (fr m0 0 - BitVec.ofNat 64 D.rt.budget).toNat = (rspOf m0).toNat - 512 - D.rt.budget := by
        rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), hF0]
        omega
      have e0 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := D.S) h01
      unfold scratchRet
      rw [NativeRustcX64.Sym.inRange_iff (by rw [eS]; omega), eS] at hq
      rw [NativeRustcX64.Sym.inRange_iff (by rw [e0]; omega), e0]
      omega
    refine ⟨t1, t2.mono fun q hq => (C.acc q (hq.imp (hlow q) Or.symm)).2, ⟨S.pre, S.stk, fun q hq => ?_, t3.frame⟩,
      _, t3⟩
    -- the claim's rows and what it reads are off all that changed
    obtain ⟨u1, -, u3, -, u5⟩ := h.use hq
    refine (t2 q fun h' => ?_).trans (S.mem q hq)
    rcases h' with h' | h' | h'
    · exact u1 (LocalJob.scratch_local S.stk hco (hlow q h'))
    · exact u3 (hh q (lines_words ht h'))
    · exact u5 _ hco.2.2 h'

end

end

#guard_axioms resize_run

end ProverX64V3Clmul.Ntt.GatheredRun
