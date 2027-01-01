module

public import ProverX64V3Clmul.Ntt.Deep.IpSeg0
import ProverAsm.Heavy

/-!
# `DeepPass::in_place`'s closure on the pool: the borrow, and the growth of the worker's lines

- `linesV_eval`, `cRoomV_eval`: the lines that a task needs, and the tests on them, as numbers.
- `alive_run`: from `register`'s return to the borrow. `take_run`: from the borrow to the lines ready (`Ready`), or to
  the call of `do_reserve_and_handle` (`AtReserve`).
- `Cx.rroom`, `Cx.racc`: the premises of `ReservePcsSeg` on the frames, the cell and the GOT slots.
- `gbase_stk`, `gbase_above`: the RSP at the entries of the allocator's functions is 288 bytes below the closure's.
- `keep_call`: a byte of the claim's footprint that a call of the runtime leaves as it was.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun reserveSym keep_byte)

set_option Elab.async false

@[expose] public section

/-- **At the call of `do_reserve_and_handle`**: `line` has fewer lines than the task needs. -/
structure AtReserve [Host] (k : Nat) (x : IpArgs) (m0 : MachineData) (i : Nat) (cell : BitVec 64)
    (line : BitVec 64 × Nat) (len : Nat) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! reserveSym
  ret : retOf st.data = Host.addrOf (k + 240)
  rsp : rspOf st.data = fr m0 0
  df : st.data.df = false
  grows : Grows x m0 cell len st.data.dmem
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  short : 8 * len < x.chunk
  few : line.2 < x.need
  rdi : reg st.data .rdi = cell + 8#64
  rsi : reg st.data .rsi = BitVec.ofNat 64 len
  rdx : reg st.data .rdx = BitVec.ofNat 64 (x.need - len)
  rcx : reg st.data .rcx = 64#64
  r8 : reg st.data .r8 = 64#64
  rbx : reg st.data .rbx = BitVec.ofNat 64 len
  r12 : reg st.data .r12 = BitVec.ofNat 64 x.need
  task : Task x i (reg st.data)

end

public section

/-! ## The numbers of the lines -/

section
variable [Kraken.Labels] {env : Env} {n len cap : Nat}

omit [Kraken.Labels] in
theorem and7V (a : BitVec 64) : (BinOp.apply .and .W32 a (BitVec.ofNat 64 7)).toNat = a.toNat % 8 := by
  have a7 : ∀ a : Nat, a &&& 7 = a % 8 := fun a => Nat.and_two_pow_sub_one_eq_mod a 3
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, a7]
  omega

/-- The lines of `n` words. -/
theorem linesV_eval (hn' : env.load 0 24 8 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    linesV.eval env = BitVec.ofNat 64 ((n + 7) / 8) := by
  have e : (BitVec.ofNat 64 n >>> 3).toNat = n / 8 := by
    rw [BitVec.toNat_ushiftRight, toNat_ofNat_lt hn, Nat.shiftRight_eq_div_pow]
  have hz : (SBool.cmp .ult .W64 (.bin .and .W32 needV (.lit 7)) (.lit 1)).eval env = decide (n % 8 = 0) := by
    have e := and7V (env.load 0 24 8)
    rw [hn', toNat_ofNat_lt hn] at e
    show (low .W64 (BinOp.apply .and .W32 (env.load 0 24 8) (BitVec.ofNat 64 7))).ult
      (low .W64 (BitVec.ofNat 64 1)) = _
    rw [low_W64, low_W64, hn']
    show decide (BitVec.toNat _ < (BitVec.ofNat 64 1).toNat) = _
    refine decide_eq_decide.mpr ?_
    rw [e, show (BitVec.ofNat 64 1).toNat = 1 from rfl]
    omega
  by_cases h8 : n % 8 = 0
  · rw [decide_eq_true h8] at hz
    simp only [linesV, needV, Sym.eval] at hz ⊢
    simp only [hz, ↓reduceIte, BinOp.apply, low_W64, ext_W64, hn']
    rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 by decide]
    change (BitVec.ofNat 64 n >>> 3) - BitVec.ofNat 64 18446744073709551615 - BitVec.ofNat 64 1 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_sub, e, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · rw [decide_eq_false h8] at hz
    simp only [linesV, needV, Sym.eval] at hz ⊢
    simp only [hz, Bool.false_eq_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64, hn']
    rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 by decide]
    change (BitVec.ofNat 64 n >>> 3) - BitVec.ofNat 64 18446744073709551615 - BitVec.ofNat 64 0 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_sub, e, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

theorem addV_eval (hn' : env.load 0 24 8 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hl : env.load 1 24 8 = BitVec.ofNat 64 len) (hle : len ≤ (n + 7) / 8) :
    addV.eval env = BitVec.ofNat 64 ((n + 7) / 8 - len) := by
  show BinOp.apply .sub .W64 (linesV.eval env) (env.load 1 24 8) = _
  rw [linesV_eval hn' hn, hl, ProverX64V3Clmul.Ntt.HandOver.sub_ofNat hle (by omega)]

theorem len8V_eval (hl : env.load 1 24 8 = BitVec.ofNat 64 len) : len8V.eval env = BitVec.ofNat 64 (8 * len) := by
  show BinOp.apply .mul .W64 (env.load 1 24 8) (BitVec.ofNat 64 8) = _
  rw [hl, ProverX64V3Clmul.Trace.mul_apply, Nat.mul_comm]

theorem cEnoughV_eval (hn' : env.load 0 24 8 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hl : env.load 1 24 8 = BitVec.ofNat 64 len) (hlen : 8 * len < 2 ^ 64) :
    cEnoughV.eval env = decide (n ≤ 8 * len) := by
  show (!((low .W64 (len8V.eval env)).ult (low .W64 (env.load 0 24 8)))) = _
  rw [low_W64, low_W64, len8V_eval hl, hn']
  show (!decide ((BitVec.ofNat 64 (8 * len)).toNat < (BitVec.ofNat 64 n).toNat)) = _
  rw [toNat_ofNat_lt hlen, toNat_ofNat_lt hn, ← decide_not]
  exact decide_eq_decide.mpr Nat.not_lt

/-- 152 has no run while the lines hold fewer than `n` words. -/
theorem cNoneV_eval (hn' : env.load 0 24 8 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hl : env.load 1 24 8 = BitVec.ofNat 64 len) (hlt : 8 * len < n) : cNoneV.eval env = false := by
  show ((low .W64 (linesV.eval env)).ult (low .W64 (env.load 1 24 8)) ||
    (low .W64 (linesV.eval env) == low .W64 (env.load 1 24 8))) = false
  rw [low_W64, low_W64, linesV_eval hn' hn, hl, Bool.or_eq_false_iff]
  have e1 := toNat_ofNat_lt (n := (n + 7) / 8) (by omega)
  have e2 := toNat_ofNat_lt (n := len) (by omega)
  refine ⟨?_, beq_eq_false_iff_ne.mpr fun e => ?_⟩
  · show decide ((BitVec.ofNat 64 ((n + 7) / 8)).toNat < (BitVec.ofNat 64 len).toNat) = false
    rw [e1, e2]
    exact decide_eq_false (by omega)
  · have := congrArg BitVec.toNat e
    rw [e1, e2] at this
    omega

/-- The call of `do_reserve_and_handle`: the capacity is below the lines that `n` words need. -/
theorem cRoomV_eval (hn' : env.load 0 24 8 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hl : env.load 1 24 8 = BitVec.ofNat 64 len) (hc : env.load 1 8 8 = BitVec.ofNat 64 cap) (hcap : cap < 2 ^ 64)
    (hle : len ≤ cap) (hlt : 8 * len < n) : cRoomV.eval env = decide (cap < (n + 7) / 8) := by
  have ea := addV_eval hn' hn hl (by omega)
  have ef : freeV.eval env = BitVec.ofNat 64 (cap - len) := by
    show BinOp.apply .sub .W64 (env.load 1 8 8) (env.load 1 24 8) = _
    rw [hc, hl, ProverX64V3Clmul.Ntt.HandOver.sub_ofNat hle hcap]
  have e1 := toNat_ofNat_lt (n := (n + 7) / 8 - len) (by omega)
  have e2 := toNat_ofNat_lt (n := cap - len) (by omega)
  show ((!((low .W64 (addV.eval env)).ult (low .W64 (freeV.eval env)))) &&
    (!(low .W64 (addV.eval env) == low .W64 (freeV.eval env)))) = _
  rw [low_W64, low_W64, ea, ef]
  have h1 : (BitVec.ofNat 64 ((n + 7) / 8 - len)).ult (BitVec.ofNat 64 (cap - len)) =
      decide ((n + 7) / 8 - len < cap - len) := by
    show decide ((BitVec.ofNat 64 ((n + 7) / 8 - len)).toNat < (BitVec.ofNat 64 (cap - len)).toNat) = _
    rw [e1, e2]
  have h2 : (BitVec.ofNat 64 ((n + 7) / 8 - len) == BitVec.ofNat 64 (cap - len)) =
      decide ((n + 7) / 8 - len = cap - len) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    have := congrArg BitVec.toNat e
    rwa [e1, e2] at this
  rw [h1, h2, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

end

/-! ## The bytes below the frame -/

section
variable {m0 m : MachineData} {N S : Nat}

theorem gbase_sub (m0 : MachineData) : gbase m0 = rspOf m0 - BitVec.ofNat 64 288 := by
  unfold gbase
  rw [fr_zero]
  bv_omega

/-- The closure's frame starts 128 bytes above. -/
theorem gbase_fr (m0 : MachineData) (o : Nat) : gbase m0 + BitVec.ofNat 64 (128 + o) = fr m0 o := by
  rw [gbase_sub]
  exact fr_dn m0 (j := 288) (by decide) (by decide) o

theorem gbase_stk (h0 : StackOk m0 N) (hN : 288 ≤ N) {o : Nat} (ho : o < 296) :
    scratchRet m0 N (gbase m0 + BitVec.ofNat 64 o) := by
  rw [gbase_sub]
  exact dn_stk h0 hN ho

theorem gbase_above (h0 : StackOk m0 N) (hS : S + 288 ≤ N) (hr : rspOf m = gbase m0) {o : Nat} (ho : o < 296) :
    ¬ scratch m S (gbase m0 + BitVec.ofNat 64 o) := by
  rw [gbase_sub]
  exact dn_above h0 (hr.trans (gbase_sub m0)) hS ho

/-- From offset 8 on, they are off its return address too. -/
theorem gbase_off_ret (h0 : StackOk m0 N) (hS : S + 288 ≤ N) (hr : rspOf m = gbase m0) {o : Nat} (h8 : 8 ≤ o)
    (ho : o < 296) : ¬ scratchRet m S (gbase m0 + BitVec.ofNat 64 o) := by
  have e := dn_toNat h0 (j := 288) (by omega)
  obtain ⟨h1, h2, -⟩ := h0
  rw [gbase_sub] at hr ⊢
  have e1 : (rspOf m0 - BitVec.ofNat 64 288 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 288 + o := by
    rw [toNat_add_ofNat _ _ (by omega), e]
  have e2 : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - 288 - S := by
    rw [hr, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), e]
  unfold scratchRet
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e2]; omega), e2, e1]
  omega

end

/-! ## The premises of `ReservePcsSeg`, and what a call leaves -/

section
variable [Host] {Loc : Type} {D : Disp} {x : IpArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {c : Claim} {m0 : MachineData} {γ : Ghost} {d : DataMem} {st : MachineState} {i : Nat} {line : BitVec 64 × Nat}
  {len : Nat} {sv : Reg64 → BitVec 64}

/-- **The frames, the cell and the GOT slots** of a growth. -/
theorem Cx.rroom (C : Cx D x k ka kf kr N0 P Bad c m0 γ d) :
    ReservePcsSeg.Room (resOf k m0 (cellOf D c) line sv) d := by
  have hN := C.room
  have h0 := C.pre.stack
  have hb : (gbase m0).toNat = (rspOf m0).toNat - 288 := by rw [gbase_sub]; exact dn_toNat h0 hN
  have h1 := h0.1
  have h2 := h0.2.1
  have hc40 : (cellOf D c).toNat + 40 ≤ 2 ^ 64 := C.cell_nw
  have stk : ∀ j < 136, scratchRet m0 D.S (gbase m0 + BitVec.ofNat 64 j) := fun j hj => gbase_stk h0 hN (by omega)
  refine ⟨fun j hj => C.stk_map (stk j hj), ?_, fun j hj => ?_, ?_, ?_, fun l hl => ?_⟩
  · show (gbase m0).toNat + 136 ≤ 2 ^ 64
    omega
  · show (d.get? (cellOf D c + 8#64 + BitVec.ofNat 64 j)).isSome
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact C.cell_map _ (by unfold scratchCellBytes; omega)
  · show (cellOf D c + BitVec.ofNat 64 8).toNat + 16 ≤ 2 ^ 64
    rw [toNat_add_ofNat _ 8 (by omega)]
    omega
  · refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin => ?_
    exact C.cell_stk (BarFix.sub (k := 8) hin (by decide) (by decide)) (stk j hj)
  · have hl' : l ∈ runtimeSyms := by
      simp only [ReservePcsSeg.got3, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> decide
    obtain ⟨g1, g2, -⟩ := C.ghost.1.2.2.1 l hl'
    have hw := ReservePcsSeg.W8.of_wordAt g1
    rw [ProverX64V3Clmul.Trace.ofNat_toNat'] at hw
    refine ⟨hw, g2, ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin => ?_⟩
    refine (C.facts (jWr_stk (stk j hj))).2.2.2 l hl' _ hin ?_
    rw [BarFix.at_off]
    exact BarFix.self _

/-- **A claim's steps have the growth's own bytes.** -/
theorem Cx.racc (C : Cx D x k ka kf kr N0 P Bad c m0 γ d) :
    ReservePcsSeg.Acc (X64.Conf.claim D.rt (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (resOf k m0 (cellOf D c) line sv) where
  al := by
    have := C.pre.align
    have := (rspOf m0).isLt
    show (gbase m0).toNat % 16 = 8
    rw [gbase_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  frame j hj := by
    have h : Wr0 D c m0 γ (gbase m0 + BitVec.ofNat 64 j) := jWr_stk (gbase_stk C.pre.stack C.room (by omega))
    exact ⟨rd_wr h, h⟩
  cell j hj := by
    have h : Wr0 D c m0 γ (cellOf D c + BitVec.ofNat 64 8 + BitVec.ofNat 64 j) :=
      jWr_cell (LocalJob.inRange_add (by unfold scratchCellBytes; omega) (by decide))
    exact ⟨rd_wr h, h⟩
  got l hl j hj := by
    refine .inl (.inr ⟨l, ?_, ProverAsm.Runtime.inRange_ofLt hj⟩)
    simp only [ReservePcsSeg.got3, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> decide

/-- **A byte of the footprint that a call leaves as it was**: not on the callee's stack, and not among the bytes `G`
that the call takes or writes. -/
theorem keep_call {S : Nat} {m m' : MachineData} {σ' : RtState} {G Rel : BitVec 64 → Prop}
    (hc : SegCall D True (fun _ _ => False) c m0 γ d S m) (hp : RtPostRel D.rt S γ.rt σ' G Rel m m') {q : BitVec 64}
    (hq : Wr0 D c m0 γ q) (hs : ¬ scratch m S q) (hG : ¬ G q) : m'.dmem.get? q = m.dmem.get? q :=
  have hf := hc.foot q hq
  post_keep hp (hc.kept _ hf.2.1) hf.2.2.1 hs hG

omit [Host] in
/-- The growth's words of the frame, where the frame's bytes agree. -/
theorem Grows.move {cell : BitVec 64} {d' : DataMem} (h : Grows x m0 cell len d)
    (hs : ∀ o, 8 ≤ o → o < 168 → d'.get? (fr m0 o) = d.get? (fr m0 o)) : Grows x m0 cell len d' :=
  ⟨h.frame.move (fun _ hw => bodyW_at hw) fun o h1 h2 _ => hs o h1 h2, h.add.of_agree fun j hj => by
    rw [fr_add]
    exact hs _ (by omega) (by omega)⟩

/-! ## The borrow -/

/-- The environment of the two walks: the frame and the cell. -/
theorem Cx.wf2 (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (ret : BitVec 64) :
    (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) ret).WFRo :=
  wenv_wf2 C.frame_reg ⟨C.cell_map, C.cell_nw⟩ (C.frame_apart (by decide) fun q => C.cell_stk)

theorem Cx.rd2 (C : Cx D x k ka kf kr N0 P Bad c m0 γ d) :
    ∀ p ∈ [(fr m0 0, 168), (cellOf D c, scratchCellBytes)], ∀ q, InRange p.1 p.2 q →
      Wr0 D c m0 γ q := fun p hp q hq => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact jWr_stk (C.frame_stk hq)
  · exact jWr_cell hq

/-- **From `register`'s return to the borrow**: the state byte is set to 0. -/
theorem alive_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hpc : st.pc = Host.addrOf (k + 229))
    (hrsp : rspOf st.data = fr m0 8) (hbx : reg st.data .rbx = cellOf D c)
    (hline : ScratchAt st.data.dmem (cellOf D c) line) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => s.pc = Host.addrOf (k + 99) ∧
      rspOf s.data = fr m0 8 ∧ reg s.data .rbx = cellOf D c ∧ s.data.df = st.data.df ∧
      (∀ r ∈ [Reg64.r12, .r13, .r14, .r15, .rbp], reg s.data r = reg st.data r) ∧ Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (InRange (cellOf D c) scratchCellBytes) ∧
      ScratchAt s.data.dmem (cellOf D c) line) st := by
  have hwf := C.wf2 0
  have hb1 : (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).regions[1]? =
      some (cellOf D c, scratchCellBytes) := rfl
  have hm : Match (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0) sA st.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans (fr_add m0 0 8).symm, hbx.trans (ofInt_zero _), trivial⟩ trivial
      trivial trivial
  have lb : (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).load 1 0 8 =
      BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load (by
    show WordAt st.data.dmem (cellOf D c + BitVec.ofNat 64 0) 8 0
    rw [BitVec.add_zero]
    exact hline.1)
  obtain ⟨g1, g2, g3, g4⟩ := wA_ok
  refine go C.at_.code wA hwf ⟨trivial, trivial, trivial⟩ (fun p hp q hq => rd_wr (C.rd2 p hp q hq))
    (fun r p hp _ q hq => C.rd2 p (List.mem_of_getElem? hp) q hq) hpc hm ⟨?_, ?_, trivial⟩
  · rintro s ⟨hm', -, hpc'⟩
    have hk : Kept st.data.dmem s.data.dmem := hm'.kept_ro hwf
    have hs : SameOutside st.data.dmem s.data.dmem (InRange (cellOf D c) scratchCellBytes) := fun q hq => by
      refine ProverX64V3Clmul.Trace.get?_of_unwritten hm' hwf g2 fun r hr b sz hb hin => hq ?_
      obtain rfl := List.mem_singleton.mp hr
      rw [hb1] at hb
      cases hb
      exact hin
    refine .done _ ⟨hpc', (regs_get hm' g1 List.mem_cons_self).trans (fr_add m0 0 8), (regs_get hm' g1 (r := .rbx)
      (v := .ptr 1 0) (by simp)).trans (ofInt_zero _).symm, hm'.df, fun r hr => ?_, hk, hs,
      ProverX64V3Clmul.Ntt.Transpose.ScratchAt.setAlive hline hk (fun q hq => ?_) ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact regs_get hm' g1 (r := .r12) (v := .reg .r12) (by simp)
      · exact regs_get hm' g1 (r := .r13) (v := .reg .r13) (by simp)
      · exact regs_get hm' g1 (r := .r14) (v := .reg .r14) (by simp)
      · exact regs_get hm' g1 (r := .r15) (v := .reg .r15) (by simp)
      · exact regs_get hm' g1 (r := .rbp) (v := .reg .rbp) (by simp)
    · by_cases hin : InRange (cellOf D c) scratchCellBytes q
      · rw [← BarFix.at_off (cellOf D c) q]
        refine keep_byte hm' hb1 g3 hin ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro ab rfl
        simp only
        intro h
        refine hq ?_
        show q = cellOf D c + 32#64
        rw [← BarFix.at_off (cellOf D c) q, show (q - cellOf D c).toNat = 32 by omega]
      · exact hs q hin
    · have e := hm'.mem 1 _ scratchCellBytes hb1 32 (by decide)
      unfold memByte at e
      rw [show findWrite 1 32 wA.S0.mem = some (.lit 0, 0) from
        ProverX64V3Clmul.Runtime.wroteAt_get g4 0 (by decide)] at e
      refine e.trans ?_
      show some (Sym.byteOf (BitVec.ofNat 64 0) 0) = some 0
      decide
  · -- the cell in use: its borrow flag is not 0
    rintro s ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [lb] at hc1
    exact absurd hc1 (by decide)

/-- **From the borrow** to the lines ready, or to the call of `do_reserve_and_handle`. -/
theorem take_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hpc : st.pc = Host.addrOf (k + 99))
    (hrsp : rspOf st.data = fr m0 8) (hbx : reg st.data .rbx = cellOf D c) (hdf : st.data.df = false)
    (h12 : reg st.data .r12 = x.a7) (hT : Task x i (reg st.data)) (hF : Frame (capW x m0 (cellOf D c)) m0 st.data.dmem)
    (hline : ScratchAt st.data.dmem (cellOf D c) line) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem
        (fun q => InRange (fr m0 0) 168 q ∨ InRange (cellOf D c) scratchCellBytes q) ∧
      ∃ len, Ready k x m0 i (cellOf D c) line len s ∨ AtReserve k x m0 i (cellOf D c) line len s) st := by
  obtain ⟨len, hS⟩ := ScratchF.of_scratchAt hline
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0)
    (Host.addrOf (k + 240)).toBitVec := ⟨_, rfl⟩
  have hwf : E.WFRo := hE ▸ C.wf2 _
  have hb0 : E.regions[0]? = some (fr m0 0, 168) := by rw [hE]; rfl
  have hb1 : E.regions[1]? = some (cellOf D c, scratchCellBytes) := by rw [hE]; rfl
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have hn : x.chunk < 2 ^ 64 := Nat.lt_of_le_of_lt C.at_.shape.fits (by decide)
  have fl : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ capW x m0 (cellOf D c) → E.load 0 o 8 = v := fun h => by
    rw [hE]
    exact hF.load rfl h
  have hn' : E.load 0 24 8 = BitVec.ofNat 64 x.chunk := fl (by simp [capW])
  have hl : E.load 1 24 8 = BitVec.ofNat 64 len := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load hS.2.2.2.1.1
  have hc : E.load 1 8 8 = BitVec.ofNat 64 line.2 := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load hS.2.1
  have hle : len ≤ line.2 := hS.2.2.2.1.2
  have hnw : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := hS.2.2.2.2.2.2.1
  have hcap : line.2 < 2 ^ 64 := by omega
  have hlen : 8 * len < 2 ^ 64 := by omega
  have hm : Match E sB st.data := by
    rw [hE]
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans (fr_add m0 0 8).symm, hbx.trans (ofInt_zero _), trivial⟩
      trivial trivial ⟨?_, ?_, trivial⟩
    · exact (hF.load rfl (o := 8) (v := cellOf D c) (by simp [capW, headW])).trans (ofInt_zero _)
    · exact hF.load rfl (o := 32) (v := cellOf D c + 8#64) (by simp [capW, headW])
  have hcf := cEnoughV_eval hn' hn hl hlen
  -- what a leaf leaves in memory
  have mem : ∀ {S : SState} {s : MachineState} {ws : List (Nat × Sym)}, Match E S s.data →
      takenOk ((48, .reg .r12) :: ws) S = true → (∀ w ∈ ws, w.1 = 16) →
      Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (fun q => InRange (fr m0 0) 168 q ∨
        InRange (cellOf D c) scratchCellBytes q) ∧ Frame (bodyW x m0 (cellOf D c)) m0 s.data.dmem ∧
        ScratchF s.data.dmem (cellOf D c) line (2 ^ 64 - 1) len ∧
        ∀ w ∈ ws, WordAt s.data.dmem (fr m0 w.1) 8 (w.2.eval E).toNat := by
    intro S s ws hm' ok hws
    simp only [takenOk, Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩ := ok
    have hk : Kept st.data.dmem s.data.dmem := by
      have h := hm'.kept_ro hwf
      rwa [hE0] at h
    have wrote : ∀ w ∈ (48, Sym.reg .r12) :: ws, WordAt s.data.dmem (fr m0 w.1) 8 (w.2.eval E).toNat := fun w hw => by
      have hw160 : w.1 + 8 ≤ 168 := by
        rcases List.mem_cons.mp hw with rfl | hw
        · decide
        · rw [hws w hw]
          decide
      have h := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
        (hm'.bytesAt_write hb0 hw160 (ProverX64V3Clmul.Runtime.wroteAt_get (List.all_eq_true.mp o1 w hw)))
      rwa [fr_add, Nat.zero_add] at h
    have keep : ∀ o, 8 ≤ o → o < 168 → ¬ (48 ≤ o ∧ o < 56) → ¬ (16 ≤ o ∧ o < 24) →
        s.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o h1 h2 h3 h4 => by
      have h := keep_byte hm' hb0 o3 h2 fun ab hab => by
        rcases List.mem_cons.mp hab with rfl | hab
        · simp only
          omega
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hab
        rcases List.mem_cons.mp hw with rfl | hw
        · exact h3
        · simp only [hws w hw]
          exact h4
      rwa [fr_add, Nat.zero_add, hE0] at h
    refine ⟨hk, fun q hq => ?_, ⟨fun w hw => ?_, fun j hj => ?_⟩, ?_, fun w hw => wrote w (List.mem_cons_of_mem _ hw)⟩
    · have h := ProverX64V3Clmul.Trace.get?_of_unwritten (q := q) hm' hwf o2 fun r hr b sz hb hin => hq ?_
      · rwa [hE0] at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [hb0] at hb
          cases hb
          exact .inl hin
        · rw [hb1] at hb
          cases hb
          exact .inr hin
    · rcases List.mem_cons.mp hw with rfl | hw
      · have h := wrote (48, .reg .r12) List.mem_cons_self
        rwa [show (Sym.reg .r12).eval E = x.a7 by rw [hE]; exact h12] at h
      · refine (hF.words w hw).of_agree fun j hj => ?_
        have hb := bodyW_at (capW_sub hw)
        have hb' : w.1 + 8 ≤ 48 ∨ 56 ≤ w.1 := by
          simp only [capW, headW, proW, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl <;> simp
        rw [fr_add]
        exact keep _ (by omega) (by omega) (by omega) (by omega)
    · have h := keep (160 + j) (by omega) (by omega) (by omega) (by omega)
      rw [← fr_add, fr_top] at h
      exact h.trans (hF.ret j hj)
    · refine hS.setFlag hk (R := fun q => s.data.dmem.get? q ≠ st.data.dmem.get? q)
        (fun q hq => Classical.not_not.mp hq) (fun j h8 hj hne => hne ?_)
        (ProverX64V3Clmul.Ntt.Transpose.wordAt_m1 (hm'.bytesAt_write hb1 (o := 0) (by decide)
          (ProverX64V3Clmul.Runtime.wroteAt_get o5)))
      have h := keep_byte hm' hb1 o4 hj (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro ab rfl
        simp only
        omega)
      rwa [hE0] at h
  have task : ∀ {S : SState} {s : MachineState} {rs : List (Reg64 × Sym)}, Match E S s.data →
      regsOk rs S = true → (∀ w ∈ keepRs, w ∈ rs) → Task x i (reg s.data) := fun {S s rs} hm' hr hsub => by
    have g : ∀ r, (r, Sym.reg r) ∈ keepRs → reg s.data r = reg st.data r := fun r h => by
      have e := regs_get hm' hr (hsub _ h)
      rw [hE] at e
      exact e
    exact ⟨(g .r13 (by simp [keepRs])).trans hT.r13, (g .rbp (by simp [keepRs])).trans hT.rbp,
      (g .r14 (by simp [keepRs])).trans hT.r14, (g .r15 (by simp [keepRs])).trans hT.r15⟩
  have rsp8 : ∀ {S : SState} {s : MachineState} {rs : List (Reg64 × Sym)}, Match E S s.data →
      regsOk ((.rsp, .ptr 0 8) :: rs) S = true → rspOf s.data = fr m0 8 := fun hm' hr => by
    refine (regs_get hm' hr List.mem_cons_self).trans ?_
    rw [hE]
    exact fr_add m0 0 8
  obtain ⟨⟨f1, f2⟩, ⟨r1, r2⟩, p1, p2⟩ := wB_ok
  subst hE
  refine go C.at_.code wB_run hwf ⟨trivial, trivial, rfl, trivial, trivial⟩ (fun p hp q hq => rd_wr (C.rd2 p hp q hq))
    (fun r p hp _ q hq => C.rd2 p (List.mem_of_getElem? hp) q hq) hpc hm ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- 157
    rintro s ⟨hm', ⟨h1, -⟩, hpc'⟩
    obtain ⟨a1, a2, a3, a4, -⟩ := mem hm' f1 fun _ h => absurd h List.not_mem_nil
    rw [hcf] at h1
    exact .done _ ⟨a1, a2, len, .inl ⟨rsp8 hm' f2, hm'.df.trans hdf, a3, a4,
      task hm' f2 fun w hw => by simp only [List.mem_cons]; exact .inr (.inr (.inr hw)),
      .inl ⟨hpc', of_decide_eq_true h1, (regs_get hm' f2 (r := .r12) (v := len8V) (by simp)).trans (len8V_eval hl),
        (regs_get hm' f2 (r := .rsi) (v := needV) (by simp)).trans hn'⟩⟩⟩
  · -- 152
    rintro s ⟨-, ⟨h1, h2, -⟩, -⟩
    exfalso
    rw [hcf] at h2
    have h2 := of_decide_eq_false h2
    rw [cNoneV_eval hn' hn hl (by omega)] at h1
    exact Bool.false_ne_true h1
  · -- the call
    rintro s ⟨hm', ⟨h1, -, h2, -⟩, hpc'⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := mem hm' r1 fun w hw => by rw [List.mem_singleton] at hw; rw [hw]
    rw [hcf] at h2
    have h2 := of_decide_eq_false h2
    rw [cRoomV_eval hn' hn hl hc hcap hle (by omega)] at h1
    have h1 := of_decide_eq_true h1
    have hadd := addV_eval hn' hn hl (by omega)
    have hw := a5 (16, addV) (by simp)
    rw [hadd, toNat_ofNat_lt (by omega)] at hw
    exact .done _ ⟨a1, a2, len, .inr ⟨hpc'.1, hpc'.2,
      (regs_get hm' r2 (r := .rsp) (v := .ptr 0 0) (by simp)).trans (ofInt_zero _).symm, hm'.df.trans hdf, ⟨a3, hw⟩, a4,
      by omega, h1, (regs_get hm' r2 (r := .rdi) (v := .load 0 32 8) (by simp)).trans (fl (by simp [capW, headW])),
      (regs_get hm' r2 (r := .rsi) (v := lenV) (by simp)).trans hl,
      (regs_get hm' r2 (r := .rdx) (v := addV) (by simp)).trans hadd,
      regs_get hm' r2 (r := .rcx) (v := .lit 64) (by simp), regs_get hm' r2 (r := .r8) (v := .lit 64) (by simp),
      (regs_get hm' r2 (r := .rbx) (v := lenV) (by simp)).trans hl,
      (regs_get hm' r2 (r := .r12) (v := linesV) (by simp)).trans (linesV_eval hn' hn),
      task hm' r2 fun w hw => by
        simp only [List.mem_cons]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hw)))))))⟩⟩
  · -- 122
    rintro s ⟨hm', ⟨h1, -, h2, -⟩, hpc'⟩
    obtain ⟨a1, a2, a3, a4, -⟩ := mem hm' p1 fun _ h => absurd h List.not_mem_nil
    rw [hcf] at h2
    have h2 := of_decide_eq_false h2
    rw [cRoomV_eval hn' hn hl hc hcap hle (by omega)] at h1
    have h1 := of_decide_eq_false h1
    exact .done _ ⟨a1, a2, len, .inl ⟨rsp8 hm' p2, hm'.df.trans hdf, a3, a4, task hm' p2 fun w hw => by
        simp only [List.mem_cons]
        exact .inr (.inr (.inr (.inr (.inr hw)))),
      .inr ⟨.inr ⟨hpc', (regs_get hm' p2 (r := .rcx) (v := lenV) (by simp)).trans hl,
        (regs_get hm' p2 (r := .rdx) (v := addV) (by simp)).trans (addV_eval hn' hn hl (by omega))⟩, by omega,
        by unfold IpArgs.need; omega, (regs_get hm' p2 (r := .rbx) (v := lenV) (by simp)).trans hl,
        (regs_get hm' p2 (r := .r12) (v := linesV) (by simp)).trans (linesV_eval hn' hn)⟩⟩⟩

end

end

#guard_axioms Cx.rroom
#guard_axioms Cx.racc
#guard_axioms alive_run
#guard_axioms take_run

end ProverX64V3Clmul.Ntt.Deep
