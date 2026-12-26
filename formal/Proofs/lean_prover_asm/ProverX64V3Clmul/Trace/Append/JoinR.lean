module

public import ProverX64V3Clmul.Trace.Append.Join
public meta import ProverX64V3Clmul.Trace.Append.Join

/-!
# The other tables' joins, in `RowSet::append` (x86-64)

Each table's dispatch joins the pool after `drain` returns with the sequence `set_join` walks for
`SET` (`ProverX64V3Clmul.Runtime.Join` lists it), compiled once per table. The `XOR`, `MUL`, `DEREF`
and `JUMP` joins are `SET`'s with other labels, the `Pool` in R13 and the dispatch lock's address in
the frame's word at `Tbl.lockSlot` (`24`, `SET`'s `160`). The `KECCAK` join has the `Pool` in R12,
the lock's address in RBX and `CLOSED` in R13 (set before `drain`'s call).

**`rjoin`** proves the join once for a segment (`jseg`), from two walks' facts: the head's walk to
the `CLOSED` loop (`jHS`, its one leaf `HOk`), and the loop's walk (`jLS`), each leaf of which either
takes a branch the `Pool` at `drain`'s return rules out (`deadJ`: a panic in progress, a poisoned or
contended lock, a payload, `exited` or `entry` not `0`) or ends at the join's end with the join's
writes (`JFin`). The tables' walks (`sym_walk`) and their leaves' checks (`JLeaf`) are below.

**`tbl_join`**: from `drain`'s return of table `tb` (not `SET`), the machine reaches `Tbl.lJ tb`
with the `Pool` changed only at the join's offsets (`JoinPost`).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-! ## The segments -/

/-- The `XOR` join, blocks 57 to 72. -/
def xorJSeg : List Directive :=
  b57 ++ (b58 ++ (b59 ++ (b60 ++ (b61 ++ (b62 ++ (b63 ++ (b64 ++ (b65 ++ (b66 ++ (b67 ++ (b68 ++
    (b69 ++ (b70 ++ (b71 ++ b72))))))))))))))

theorem xorJSeg_in_code : xorJSeg.IsInfixAt code b57Offset := by
  have h71 := isInfixAt_append_of' b71_in_code b71_next b72_in_code
  have h70 := isInfixAt_append_of' b70_in_code b70_next h71
  have h69 := isInfixAt_append_of' b69_in_code b69_next h70
  have h68 := isInfixAt_append_of' b68_in_code b68_next h69
  have h67 := isInfixAt_append_of' b67_in_code b67_next h68
  have h66 := isInfixAt_append_of' b66_in_code b66_next h67
  have h65 := isInfixAt_append_of' b65_in_code b65_next h66
  have h64 := isInfixAt_append_of' b64_in_code b64_next h65
  have h63 := isInfixAt_append_of' b63_in_code b63_next h64
  have h62 := isInfixAt_append_of' b62_in_code b62_next h63
  have h61 := isInfixAt_append_of' b61_in_code b61_next h62
  have h60 := isInfixAt_append_of' b60_in_code b60_next h61
  have h59 := isInfixAt_append_of' b59_in_code b59_next h60
  have h58 := isInfixAt_append_of' b58_in_code b58_next h59
  exact isInfixAt_append_of' b57_in_code b57_next h58

/-- The `MUL` join, blocks 186 to 201. -/
def mulJSeg : List Directive :=
  b186 ++ (b187 ++ (b188 ++ (b189 ++ (b190 ++ (b191 ++ (b192 ++ (b193 ++ (b194 ++ (b195 ++ (b196 ++
    (b197 ++ (b198 ++ (b199 ++ (b200 ++ b201))))))))))))))

theorem mulJSeg_in_code : mulJSeg.IsInfixAt code b186Offset := by
  have h200 := isInfixAt_append_of' b200_in_code b200_next b201_in_code
  have h199 := isInfixAt_append_of' b199_in_code b199_next h200
  have h198 := isInfixAt_append_of' b198_in_code b198_next h199
  have h197 := isInfixAt_append_of' b197_in_code b197_next h198
  have h196 := isInfixAt_append_of' b196_in_code b196_next h197
  have h195 := isInfixAt_append_of' b195_in_code b195_next h196
  have h194 := isInfixAt_append_of' b194_in_code b194_next h195
  have h193 := isInfixAt_append_of' b193_in_code b193_next h194
  have h192 := isInfixAt_append_of' b192_in_code b192_next h193
  have h191 := isInfixAt_append_of' b191_in_code b191_next h192
  have h190 := isInfixAt_append_of' b190_in_code b190_next h191
  have h189 := isInfixAt_append_of' b189_in_code b189_next h190
  have h188 := isInfixAt_append_of' b188_in_code b188_next h189
  have h187 := isInfixAt_append_of' b187_in_code b187_next h188
  exact isInfixAt_append_of' b186_in_code b186_next h187

/-- The `DEREF` join, blocks 447 to 462. -/
def derefJSeg : List Directive :=
  b447 ++ (b448 ++ (b449 ++ (b450 ++ (b451 ++ (b452 ++ (b453 ++ (b454 ++ (b455 ++ (b456 ++ (b457 ++
    (b458 ++ (b459 ++ (b460 ++ (b461 ++ b462))))))))))))))

theorem derefJSeg_in_code : derefJSeg.IsInfixAt code b447Offset := by
  have h461 := isInfixAt_append_of' b461_in_code b461_next b462_in_code
  have h460 := isInfixAt_append_of' b460_in_code b460_next h461
  have h459 := isInfixAt_append_of' b459_in_code b459_next h460
  have h458 := isInfixAt_append_of' b458_in_code b458_next h459
  have h457 := isInfixAt_append_of' b457_in_code b457_next h458
  have h456 := isInfixAt_append_of' b456_in_code b456_next h457
  have h455 := isInfixAt_append_of' b455_in_code b455_next h456
  have h454 := isInfixAt_append_of' b454_in_code b454_next h455
  have h453 := isInfixAt_append_of' b453_in_code b453_next h454
  have h452 := isInfixAt_append_of' b452_in_code b452_next h453
  have h451 := isInfixAt_append_of' b451_in_code b451_next h452
  have h450 := isInfixAt_append_of' b450_in_code b450_next h451
  have h449 := isInfixAt_append_of' b449_in_code b449_next h450
  have h448 := isInfixAt_append_of' b448_in_code b448_next h449
  exact isInfixAt_append_of' b447_in_code b447_next h448

/-- The `JUMP` join, blocks 577 to 592. -/
def jumpJSeg : List Directive :=
  b577 ++ (b578 ++ (b579 ++ (b580 ++ (b581 ++ (b582 ++ (b583 ++ (b584 ++ (b585 ++ (b586 ++ (b587 ++
    (b588 ++ (b589 ++ (b590 ++ (b591 ++ b592))))))))))))))

theorem jumpJSeg_in_code : jumpJSeg.IsInfixAt code b577Offset := by
  have h591 := isInfixAt_append_of' b591_in_code b591_next b592_in_code
  have h590 := isInfixAt_append_of' b590_in_code b590_next h591
  have h589 := isInfixAt_append_of' b589_in_code b589_next h590
  have h588 := isInfixAt_append_of' b588_in_code b588_next h589
  have h587 := isInfixAt_append_of' b587_in_code b587_next h588
  have h586 := isInfixAt_append_of' b586_in_code b586_next h587
  have h585 := isInfixAt_append_of' b585_in_code b585_next h586
  have h584 := isInfixAt_append_of' b584_in_code b584_next h585
  have h583 := isInfixAt_append_of' b583_in_code b583_next h584
  have h582 := isInfixAt_append_of' b582_in_code b582_next h583
  have h581 := isInfixAt_append_of' b581_in_code b581_next h582
  have h580 := isInfixAt_append_of' b580_in_code b580_next h581
  have h579 := isInfixAt_append_of' b579_in_code b579_next h580
  have h578 := isInfixAt_append_of' b578_in_code b578_next h579
  exact isInfixAt_append_of' b577_in_code b577_next h578

/-- The `KECCAK` join, blocks 708 to 723. -/
def kecJSeg : List Directive :=
  b708 ++ (b709 ++ (b710 ++ (b711 ++ (b712 ++ (b713 ++ (b714 ++ (b715 ++ (b716 ++ (b717 ++ (b718 ++
    (b719 ++ (b720 ++ (b721 ++ (b722 ++ b723))))))))))))))

theorem kecJSeg_in_code : kecJSeg.IsInfixAt code b708Offset := by
  have h722 := isInfixAt_append_of' b722_in_code b722_next b723_in_code
  have h721 := isInfixAt_append_of' b721_in_code b721_next h722
  have h720 := isInfixAt_append_of' b720_in_code b720_next h721
  have h719 := isInfixAt_append_of' b719_in_code b719_next h720
  have h718 := isInfixAt_append_of' b718_in_code b718_next h719
  have h717 := isInfixAt_append_of' b717_in_code b717_next h718
  have h716 := isInfixAt_append_of' b716_in_code b716_next h717
  have h715 := isInfixAt_append_of' b715_in_code b715_next h716
  have h714 := isInfixAt_append_of' b714_in_code b714_next h715
  have h713 := isInfixAt_append_of' b713_in_code b713_next h714
  have h712 := isInfixAt_append_of' b712_in_code b712_next h713
  have h711 := isInfixAt_append_of' b711_in_code b711_next h712
  have h710 := isInfixAt_append_of' b710_in_code b710_next h711
  have h709 := isInfixAt_append_of' b709_in_code b709_next h710
  exact isInfixAt_append_of' b708_in_code b708_next h709

namespace Tbl

/-- The join's segment of a table but `SET` (`joinSeg`). -/
def jseg : Tbl → List Directive
  | xor => xorJSeg | mul => mulJSeg | deref => derefJSeg | jump => jumpJSeg | kec => kecJSeg | set => joinSeg

/-- Where the join's segment starts: `drain`'s return. -/
def jsOff : Tbl → Nat
  | xor => b57Offset | mul => b186Offset | deref => b447Offset | jump => b577Offset | kec => b708Offset
  | set => b316Offset

/-- Where the join ends with no payload (the inline path's end too). -/
def lJ : Tbl → Label
  | xor => ".LRowSetAppend_95" | mul => ".LRowSetAppend_203" | set => ".LRowSetAppend_311"
  | deref => ".LRowSetAppend_419" | jump => ".LRowSetAppend_527" | kec => ".LRowSetAppend_634"

/-- `KECCAK`'s join has its own registers. -/
def isKec : Tbl → Bool
  | kec => true | _ => false

/-- The join's `CLOSED` loop's head and spin, the walks' cuts; `resume_unwind`'s return. -/
def jLoop : Tbl → Nat
  | xor => 3 | set => 3 | _ => 2

def jCuts (t : Tbl) : List Nat := [t.jLoop, t.jLoop + 11]

def jRet : Tbl → Nat
  | xor => 69 | set => 69 | kec => 66 | _ => 68

theorem jseg_in_code : ∀ t : Tbl, t.jseg.IsInfixAt code t.jsOff
  | xor => xorJSeg_in_code | mul => mulJSeg_in_code | deref => derefJSeg_in_code
  | jump => jumpJSeg_in_code | kec => kecJSeg_in_code | set => joinSeg_in_code

theorem jseg_ne_nil : ∀ t : Tbl, t.jseg ≠ []
  | xor => append_ne_nil (ne_nil_of_length b57_length (by decide))
  | mul => append_ne_nil (ne_nil_of_length b186_length (by decide))
  | deref => append_ne_nil (ne_nil_of_length b447_length (by decide))
  | jump => append_ne_nil (ne_nil_of_length b577_length (by decide))
  | kec => append_ne_nil (ne_nil_of_length b708_length (by decide))
  | set => append_ne_nil (ne_nil_of_length b316_length (by decide))

/-- **The join's segment, placed.** -/
theorem jseg_placed [Host] (t : Tbl) {K : Nat} (hp : Placed code K) : Placed t.jseg (K + t.jsOff) :=
  Placed.infix hp (t.jseg_in_code) (t.jseg_ne_nil)

/-- The join's segment starts at `drain`'s return. -/
theorem jsOff_eq : ∀ t : Tbl, t.pOff + t.pRet = t.jsOff
  | xor => rfl | mul => rfl | set => rfl | deref => rfl | jump => rfl | kec => rfl

end Tbl

/-! ## The walks' states and leaves -/

/-- At `drain`'s return: region 0 the frame, region 1 the `Pool`, region 2 `GLOBAL_PANIC_COUNT`;
the `Pool` in R13 and the lock's address the frame's word at `ls`, or (`KECCAK`) the `Pool` in R12,
`CLOSED` in R13 and the lock's address in RBX. -/
def jRegs (kec : Bool) : List (Reg64 × Sym) :=
  if kec then [(.rsp, .ptr 0 8), (.r12, .ptr 1 0), (.r13, .lit closedBit), (.rbx, .ptr 1 536)]
  else [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)]

def jAl (kec : Bool) (ls : Nat) : List (Sym × Nat × Int) :=
  if kec then [] else [(.load 0 (ls + 8) 8, 1, 536)]

def jHS (kec : Bool) (ls : Nat) : SState :=
  initRo [2] [176, 640, 8] (jRegs kec) [(globalPanicCountLabel, 2)] [] (jAl kec ls)

/-- At the `CLOSED` loop: `entry`'s old value (`0`) in RAX, `CLOSED` in RDX (R13 for `KECCAK`). -/
def jLRegs (kec : Bool) : List (Reg64 × Sym) :=
  if kec then [(.rsp, .ptr 0 8), (.r12, .ptr 1 0), (.r13, .lit closedBit), (.rbx, .ptr 1 536), (.rax, .lit 0)]
  else [(.rsp, .ptr 0 8), (.r13, .ptr 1 0), (.rax, .lit 0), (.rdx, .lit closedBit)]

def jLS (kec : Bool) (ls : Nat) : SState :=
  initRo [2] [176, 640, 8] (jLRegs kec) [(globalPanicCountLabel, 2)] [] (jAl kec ls)

/-- The head's leaf: the registers kept, `entry` read into RAX, `CLOSED` in RDX (but `KECCAK`), no
write. -/
def HOk (kec : Bool) (a : SState) : Bool :=
  (jRegs kec).all (fun p ↦ a.reg p.1 == some p.2) && a.reg .rax == some (.load 1 256 8) &&
    (kec || a.reg .rdx == some (.lit closedBit)) && a.mem == []

/-- A panic in progress. -/
def jcGpc : SBool := (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 0 8) (.lit 1))
  (.bin .shl .W64 (.load 2 0 8) (.lit 1))) (.lit 0)).not

/-- The panic lock poisoned. -/
def jcPoison : SBool := (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 1 548 1))
  (.un (.zext .W8) .W32 (.load 1 548 1))) (.lit 0)).not

/-- The dispatch lock contended. -/
def jcLock2 : SBool := .cmp .eq .W32 (.load 1 536 4) (.lit 2)

/-- No payload. -/
def jcPay : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 1 552 8) (.load 1 552 8)) (.lit 0)

/-- The panic lock free. -/
def jcPL : SBool := .cmp .eq .W32 (.lit 0) (.load 1 544 4)

/-- `exited` the joined count (`0`). -/
def jcExit : SBool := .cmp .eq .W64 (.load 1 384 8) (.lit 0)

/-- `entry` as read (`0`). -/
def jcEntry : SBool := .cmp .eq .W64 (.lit 0) (.load 1 256 8)

/-- The branches the `Pool` at `drain`'s return rules out. -/
def deadJ : List (SBool × Bool) :=
  [(jcGpc, true), (jcPoison, true), (jcLock2, true), (jcPay, false), (jcPL, false), (jcExit, false),
    (jcEntry, false)]

/-- A leaf at the join's end `l`: the join's writes (`entry` `CLOSED`, both locks' futex words and
the payload's first word `0`, the `Pool`'s only), RSP the frame. -/
def JFin (l : Label) (lf : Leaf) : Bool :=
  lf.stop == .out l && writesIn [1] lf.S &&
    lf.S.mem.all (fun w ↦ w.r != 1 || joinRanges w.off (w.off + w.n)) &&
    wroteAt 1 256 8 (.lit 9223372036854775808) lf.S.mem && wroteAt 1 536 4 (.lit 0) lf.S.mem &&
    wroteAt 1 544 4 (.lit 0) lf.S.mem && wroteAt 1 552 8 (.lit 0) lf.S.mem &&
    lf.S.reg .rsp == some (.ptr 0 8)

/-- A call leaf returns to `i`. -/
def retIs (i : Nat) : Stop → Bool
  | .call _ j => j == i
  | .callAt _ j => j == i
  | _ => true

/-- A leaf of the loop's walk: ruled out (`deadJ`) or at the join's end (`JFin`). -/
def JLeaf (l : Label) (i : Nat) (lf : Leaf) : Bool :=
  (lf.conds.any (deadJ.contains ·) || JFin l lf) && retIs i lf.stop

/-! ## The join, from the walks' facts -/

section
variable [Kraken.Labels]

/-- **What a join takes at `drain`'s return**, memory `d`: the frame `F` data memory that does not
wrap, the `Pool` at `p` as `JoinAt` states, apart from the frame and from `GLOBAL_PANIC_COUNT`, and
the lock's address in the frame's word at `ls` (but `KECCAK`). -/
structure RJoinCtx (kec : Bool) (ls : Nat) (F p : BitVec 64) (d : DataMem) : Prop where
  join : JoinAt p d
  frameMapped : Mapped d (F - 8#64) 176
  frameNw : NoWrap (F - 8#64) 176
  lock : kec = false → WordAt d (slot F ls) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat
  apartF : Apart (F - 8#64) 176 p poolBytes
  apartG : Apart p poolBytes (addrOf globalPanicCountLabel) 8
  apartFG : Apart (F - 8#64) 176 (addrOf globalPanicCountLabel) 8

/-- The branches `deadJ` lists are not taken with the `Pool` as `JoinAt` states. -/
theorem deadJ_false {env : Env} (L256 : env.load 1 256 8 = BitVec.ofNat 64 0)
    (L384 : env.load 1 384 8 = BitVec.ofNat 64 0) (L536 : env.load 1 536 4 = BitVec.ofNat 64 1)
    (L544 : env.load 1 544 4 = BitVec.ofNat 64 0) (L548 : env.load 1 548 1 = BitVec.ofNat 64 0)
    (L552 : env.load 1 552 8 = BitVec.ofNat 64 0) (LG : env.load 2 0 8 = BitVec.ofNat 64 0)
    {c : SBool} {b : Bool} (h : (c, b) ∈ deadJ) : c.eval env ≠ b := by
  simp only [deadJ, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [jcGpc, SBool.eval, Sym.eval, LG, CmpOp.apply, BinOp.apply, Sym.low, ext]
  · simp [jcPoison, SBool.eval, Sym.eval, L548, CmpOp.apply, BinOp.apply, UnOp.apply, Sym.low, ext]
  · simp [jcLock2, SBool.eval, Sym.eval, L536, CmpOp.apply, Sym.low]
  · simp [jcPay, SBool.eval, Sym.eval, L552, CmpOp.apply, BinOp.apply, Sym.low]
  · simp [jcPL, SBool.eval, Sym.eval, L544, CmpOp.apply, Sym.low]
  · simp [jcExit, SBool.eval, Sym.eval, L384, CmpOp.apply, Sym.low]
  · simp [jcEntry, SBool.eval, Sym.eval, L256, CmpOp.apply, Sym.low]

end

section
variable [Host]

/-- **A join, from its walks**: with the head's walk to the `CLOSED` loop (`HOk`) and the loop's
walk's leaves each ruled out or at `l` (`JLeaf`), from `drain`'s return with the `Pool` as
`RJoinCtx` states, the machine reaches `l`, RSP the frame, the `Pool` changed only at the join's
offsets (`JoinPost`). -/
theorem rjoin {seg : List Directive} {cuts : List Nat} {kec : Bool} {ls iL iR : Nat} {l : Label}
    {a0 : SState} {lv : List Leaf}
    (hA : run seg (jumpTable seg) cuts 0 (jHS kec ls) = some [⟨[], a0, .at iL⟩]) (ha0 : HOk kec a0 = true)
    (hB : run seg (jumpTable seg) cuts iL (jLS kec ls) = some lv) (hlv : lv.all (JLeaf l iR) = true)
    {kj : Nat} (hp : Placed seg kj) {F p : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (kj + 0)) (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false)
    (hrp : reg st.data (if kec then .r12 else .r13) = p)
    (hk : kec = true → reg st.data .r13 = BitVec.ofNat 64 closedBit ∧
      reg st.data .rbx = p + BitVec.ofNat 64 poolDispatchLock)
    (hc : RJoinCtx kec ls F p st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! l ∧
      reg st'.data .rsp = F ∧ st'.data.df = false ∧ JoinPost p st.data.dmem st'.data.dmem) st := by
  obtain ⟨hj, hfm, hfnw, hlk, hapF, hapG, hapFG⟩ := hc
  set d := st.data.dmem with hd
  have hgm : Mapped d (addrOf globalPanicCountLabel) 8 := fun i hi ↦ hj.noPanic.1 i hi
  let mkEnv : MachineData → Env := fun m ↦ { Env.ofMachine m [(F - 8#64, 176), (p, poolBytes),
    (addrOf globalPanicCountLabel, 8)] (fun _ ↦ 0) (Host.addrOf (kj + iR)).toBitVec with roRegions := [2] }
  have hwfE : ∀ m : MachineData, m.dmem = d → (mkEnv m).WFRo := fun m hm ↦ by
    have e : (mkEnv m).mem0 = d := hm
    refine Env.wf_of_ro (env := mkEnv m) ⟨⟨by rw [e]; exact hfm, hfnw⟩, ⟨by rw [e]; exact hj.mapped, hj.nw⟩,
      ⟨by rw [e]; exact hgm, hj.panicNw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [mkEnv, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact hapF
      · exact hapFG
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm hapF
      · exact hapG
  have hb1 : ∀ m : MachineData, (mkEnv m).base 1 = p := fun _ ↦ rfl
  have hal : ∀ m : MachineData, m.dmem = d →
      AllOf (fun q ↦ q.1.eval (mkEnv m) = (mkEnv m).base q.2.1 + BitVec.ofInt 64 q.2.2) (jAl kec ls) :=
    fun m hm ↦ by
      cases kec
      · refine ⟨?_, trivial⟩
        show (mkEnv m).load 0 (ls + 8) 8 = _
        rw [frame_load (o := ls) rfl rfl (by rw [show (mkEnv m).mem0 = m.dmem from rfl, hm]; exact hlk rfl),
          ofNat_toNat', hb1, show BitVec.ofInt 64 536 = BitVec.ofNat 64 poolDispatchLock by decide]
      · trivial
  have hrsp8 : reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8 := by rw [hrsp, fb_add8]
  have hp0 : reg st.data (if kec then .r12 else .r13) = p + BitVec.ofInt 64 0 := by
    rw [hrp, add_ofInt_zero]
  have hm0 : Match (mkEnv st.data) (jHS kec ls) st.data := by
    cases kec
    · exact match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨hrsp8, hp0, trivial⟩ ⟨rfl, trivial⟩ trivial
        (hal _ rfl)
    · obtain ⟨h13, hbx⟩ := hk rfl
      exact match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨hrsp8, hp0, h13,
        hbx.trans (by rw [show BitVec.ofNat 64 poolDispatchLock = BitVec.ofInt 64 536 by decide]; rfl), trivial⟩ ⟨rfl, trivial⟩ trivial (hal _ rfl)
  refine walk_then hp hA (hwfE _ rfl) ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d1, pc1⟩ ⟨hm1, -, hpc1⟩
  simp only [Stop.Ok] at hpc1
  subst hpc1
  -- The head's leaf: registers kept, `entry` in RAX, no write.
  simp only [HOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at ha0
  obtain ⟨⟨⟨hka, hax⟩, hdx⟩, hmem⟩ := ha0
  have hd1 : d1.dmem = d := hm1.dmem_eq_ro (hwfE _ rfl) hmem
  have hwf := hwfE d1 hd1
  have hmem' : (mkEnv d1).mem0 = d := hd1
  have hL : ∀ {o n v : Nat}, WordAt d (p + BitVec.ofNat 64 o) n v → (mkEnv d1).load 1 o n = BitVec.ofNat 64 v :=
    fun h ↦ eval_load (by rw [hmem']; exact h)
  have L256 : (mkEnv d1).load 1 256 8 = BitVec.ofNat 64 0 := hL hj.entry
  have L384 : (mkEnv d1).load 1 384 8 = BitVec.ofNat 64 0 := hL hj.exited
  have L536 : (mkEnv d1).load 1 536 4 = BitVec.ofNat 64 1 := hL hj.lock
  have L544 : (mkEnv d1).load 1 544 4 = BitVec.ofNat 64 0 := hL hj.panicFutex
  have L548 : (mkEnv d1).load 1 548 1 = BitVec.ofNat 64 0 := hL hj.panicPoison
  have L552 : (mkEnv d1).load 1 552 8 = BitVec.ofNat 64 0 := hL hj.payload
  have LG : (mkEnv d1).load 2 0 8 = BitVec.ofNat 64 0 := by
    refine eval_load ?_
    rw [hmem', show (mkEnv d1).base 2 = addrOf globalPanicCountLabel from rfl, add_ofNat_zero]
    exact hj.noPanic
  have hrax : reg d1 .rax = BitVec.ofNat 64 0 :=
    (hm1.regs .rax (.load 1 256 8) hax).trans (show (mkEnv st.data).load 1 256 8 = _ from
      eval_load (by rw [show (mkEnv st.data).mem0 = d from rfl]; exact hj.entry))
  -- A register the head's walk keeps (its value a constant or the `Pool`'s address).
  have hk' : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ jRegs kec → reg d1 r = v.eval (mkEnv st.data) :=
    fun h ↦ hm1.regs _ _ (hka _ h)
  have hm2 : Match (mkEnv d1) (jLS kec ls) d1 := by
    cases kec
    · exact match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨(hk' (r := .rsp) (v := .ptr 0 8) (by simp [jRegs])).trans rfl,
        (hk' (r := .r13) (v := .ptr 1 0) (by simp [jRegs])).trans rfl, hrax, (hm1.regs .rdx _ (hdx.resolve_left (by decide))).trans rfl,
        trivial⟩ ⟨rfl, trivial⟩ trivial (hal _ hd1)
    · exact match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨(hk' (r := .rsp) (v := .ptr 0 8) (by simp [jRegs])).trans rfl,
        (hk' (r := .r12) (v := .ptr 1 0) (by simp [jRegs])).trans rfl,
        (hk' (r := .r13) (v := .lit closedBit) (by simp [jRegs])).trans rfl,
        (hk' (r := .rbx) (v := .ptr 1 536) (by simp [jRegs])).trans rfl,
        hrax, trivial⟩ ⟨rfl, trivial⟩ trivial (hal _ hd1)
  have hdf1 : d1.df = false := hm1.df.trans hdf
  have hb1r : (mkEnv d1).regions[1]? = some (p, poolBytes) := rfl
  have hzero : ∀ {S' : SState} {d' : MachineData} {o n : Nat}, Match (mkEnv d1) S' d' → o + n ≤ poolBytes →
      wroteAt 1 o n (.lit 0) S'.mem = true → WordAt d'.dmem (p + BitVec.ofNat 64 o) n 0 :=
    fun {S' d' o n} hm' hon hw ↦ wordAt_zero_iff.mpr fun i hi ↦ by
      have := hm'.bytesAt_write hb1r hon (wroteAt_get hw) i (by rw [List.length_map, List.length_range]; exact hi)
      rw [this]
      simp [Sym.eval, byteOf]
  refine walk_cases hp hB hwf (fun lf hlf ↦ ?_) (st := ⟨d1, _⟩) rfl hm2 fun lf hlf st' ⟨hm', hcs, hpc'⟩ ↦ ?_
  · have h := (List.all_eq_true.mp hlv lf hlf)
    simp only [JLeaf, Bool.and_eq_true] at h
    have hr := h.2
    revert hr
    cases lf.stop <;> simp [retIs, Stop.RetOk] <;> rintro rfl <;> rfl
  have h := (List.all_eq_true.mp hlv lf hlf)
  simp only [JLeaf, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h
  rcases h.1 with ⟨c, hc, hdead⟩ | hfin
  · exact absurd (mem_of_allOf hcs hc)
      (deadJ_false L256 L384 L536 L544 L548 L552 LG (List.contains_iff_mem.mp hdead))
  simp only [JFin, Bool.and_eq_true, beq_iff_eq] at hfin
  obtain ⟨⟨⟨⟨⟨⟨⟨hst, hwi⟩, hko⟩, h256⟩, h536⟩, h544⟩, h552⟩, hsp⟩ := hfin
  rw [hst] at hpc'
  refine .done _ ⟨hpc', (hm'.regs .rsp _ hsp).trans (fb_add8 F), hm'.df.trans hdf1, ⟨?_, ?_, ?_,
    hzero hm' (by decide) h536, hzero hm' (by decide) h544, ?_⟩⟩
  · have := hm'.kept_ro hwf
    rwa [hmem'] at this
  · intro q hq
    rw [← hmem']
    by_cases hin : InRange p poolBytes q
    · have hi : (q - p).toNat < poolBytes := hin
      have := hm'.mem 1 p poolBytes hb1r (q - p).toNat hi
      unfold memByte at this
      rw [findWrite_none_of_all hko (fun a b hab hab' ↦ by
        simp only [joinRanges, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
          beq_iff_eq, Prod.mk.injEq] at hab
        exact hq ⟨_, hi, by unfold JoinOff; omega, (addr_of_sub' p q).symm⟩), addr_of_sub'] at this
      exact this
    · refine get?_of_unwritten hm' hwf hwi fun r hr b sz hb hin' ↦ ?_
      rw [List.mem_singleton] at hr
      subst hr
      rw [hb1r] at hb
      cases hb
      exact hin hin'
  · exact wordAt_of_bytesAt (hm'.bytesAt_write hb1r (o := 256) (by decide) (wroteAt_get h256))
  · exact wordAt_of_bytesAt (hm'.bytesAt_write hb1r (o := 552) (by decide) (wroteAt_get h552))

end

end

/-! ## The tables' walks -/

set_option Elab.async false

sym_walk wxJH := run xorJSeg (jumpTable xorJSeg) Tbl.xor.jCuts 0 (jHS false 24)
sym_walk wxJL := run xorJSeg (jumpTable xorJSeg) Tbl.xor.jCuts 3 (jLS false 24)
sym_walk wmJH := run mulJSeg (jumpTable mulJSeg) Tbl.mul.jCuts 0 (jHS false 24)
sym_walk wmJL := run mulJSeg (jumpTable mulJSeg) Tbl.mul.jCuts 2 (jLS false 24)
sym_walk wdJH := run derefJSeg (jumpTable derefJSeg) Tbl.deref.jCuts 0 (jHS false 24)
sym_walk wdJL := run derefJSeg (jumpTable derefJSeg) Tbl.deref.jCuts 2 (jLS false 24)
sym_walk wjJH := run jumpJSeg (jumpTable jumpJSeg) Tbl.jump.jCuts 0 (jHS false 24)
sym_walk wjJL := run jumpJSeg (jumpTable jumpJSeg) Tbl.jump.jCuts 2 (jLS false 24)
sym_walk wsJH := run joinSeg (jumpTable joinSeg) Tbl.set.jCuts 0 (jHS false 160)
sym_walk wsJL := run joinSeg (jumpTable joinSeg) Tbl.set.jCuts 3 (jLS false 160)
sym_walk wkJH := run kecJSeg (jumpTable kecJSeg) Tbl.kec.jCuts 0 (jHS true 24)
sym_walk wkJL := run kecJSeg (jumpTable kecJSeg) Tbl.kec.jCuts 2 (jLS true 24)

@[expose] public section

/-- The join's two walks for table `t`, and their leaves' checks. -/
structure JWalks (t : Tbl) : Prop where
  head : ∃ a0, run t.jseg (jumpTable t.jseg) t.jCuts 0 (jHS t.isKec t.lockSlot) =
    some [⟨[], a0, .at t.jLoop⟩] ∧ HOk t.isKec a0 = true
  loop : ∃ lv, run t.jseg (jumpTable t.jseg) t.jCuts t.jLoop (jLS t.isKec t.lockSlot) = some lv ∧
    lv.all (JLeaf t.lJ t.jRet) = true

theorem xor_jwalks : JWalks .xor :=
  ⟨⟨wxJH.S0, wxJH, by decide +kernel⟩, ⟨_, wxJL, by decide +kernel⟩⟩

theorem mul_jwalks : JWalks .mul :=
  ⟨⟨wmJH.S0, wmJH, by decide +kernel⟩, ⟨_, wmJL, by decide +kernel⟩⟩

theorem deref_jwalks : JWalks .deref :=
  ⟨⟨wdJH.S0, wdJH, by decide +kernel⟩, ⟨_, wdJL, by decide +kernel⟩⟩

theorem jump_jwalks : JWalks .jump :=
  ⟨⟨wjJH.S0, wjJH, by decide +kernel⟩, ⟨_, wjJL, by decide +kernel⟩⟩

theorem kec_jwalks : JWalks .kec :=
  ⟨⟨wkJH.S0, wkJH, by decide +kernel⟩, ⟨_, wkJL, by decide +kernel⟩⟩


theorem set_jwalks : JWalks .set :=
  ⟨⟨wsJH.S0, wsJH, by decide +kernel⟩, ⟨_, wsJL, by decide +kernel⟩⟩

theorem Tbl.jwalks : ∀ t : Tbl, JWalks t
  | xor => xor_jwalks | mul => mul_jwalks | set => set_jwalks | deref => deref_jwalks
  | jump => jump_jwalks | kec => kec_jwalks

/-! ## A table's join -/

/-- The register that holds the `Pool` at the join (`Tbl.rPool`). -/
theorem Tbl.rPool_eq : ∀ t : Tbl, t.rPool = if t.isKec then .r12 else .r13
  | xor => rfl | mul => rfl | set => rfl | deref => rfl | jump => rfl | kec => rfl

section
variable [Host]

/-- **Table `t`'s join**, from `drain`'s return (`Tbl.jsOff`) with the `Pool` as `RJoinCtx` states
(the lock's address at `Tbl.lockSlot`, or in RBX with `CLOSED` in R13 for `KECCAK`): the machine
reaches `Tbl.lJ`, RSP the frame, the `Pool` changed only at the join's offsets (`JoinPost`). -/
theorem tbl_join (t : Tbl) {K0 : Nat} (hcode : Placed code K0) {F p : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (K0 + t.jsOff + 0)) (hrsp : reg st.data .rsp = F)
    (hdf : st.data.df = false) (hrp : reg st.data t.rPool = p)
    (hk : t.isKec = true → reg st.data .r13 = BitVec.ofNat 64 closedBit ∧
      reg st.data .rbx = p + BitVec.ofNat 64 poolDispatchLock)
    (hc : RJoinCtx t.isKec t.lockSlot F p st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! t.lJ ∧
      reg st'.data .rsp = F ∧ st'.data.df = false ∧ JoinPost p st.data.dmem st'.data.dmem) st := by
  obtain ⟨⟨a0, hA, ha0⟩, ⟨lv, hB, hlv⟩⟩ := t.jwalks
  exact rjoin hA ha0 hB hlv (t.jseg_placed hcode) hpc hrsp hdf (t.rPool_eq ▸ hrp) hk hc

end

end

end ProverX64V3Clmul.Trace.Append
