module

public import ProverAsm.Bus.X64.Balance.Runs.FilFirst
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A window's delta in `leaf::prove_balance`: its start (directives 1991 to 2034)

`Dl`: the delta's terms so far are `ts`, a `Vec` at `272` with the buffer `dv`. `DlEnd`: the delta is done (directive 2164). `win_start`: from the window `j` (1991) to the delta that has the terms of the sorted block `j`, before the first term of block `j + 1` (2034), or at the end, if that has none.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Sort
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Leaves (LeafBlock Term)
open ProverAsm.Bus.X64.Balance.Steps (filledOf filledOf_length dts dts_zero)

/-- The values at the ghosts of a walk. -/
local macro "ev" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Sym.eval, env_vars, pG_18, pG_19, pG_20, pG_21, pG_22, pG_23, pG_24, pG_25, pG_26, pG_27, pG_28, pG_29, pG_30, pG_31, pG_32, pG_33, pG_34, pG_35, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq] $(l)?)

@[expose] public section

/-- The sorted block `i`. -/
def sBlk (bs : List LeafBlock) (js : List Nat) (i : Nat) : LeafBlock := (blksOf bs js).getD i default

/-- **The delta of window `j` has the terms `ts`** in the buffer `dv`, and term `t` of block `j + 1`, whose terms are at `tp`, is the one at R14 (directives 2034 and 2087). -/
structure Dl [Kraken.Labels] (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own1 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d1 : MachineData) (js : List Nat) (ps fb : BitVec 64 × Nat) (ft : Nat → BitVec 64 × Nat) (j : Nat) (tp : BitVec 64) (dv : BitVec 64 × Nat)
    (ts : Array Term) (t : Nat) (m : MachineData) : Prop where
  win : Win c bs buf own1 lines d1 js ps fb ft j (vb 48 dv) m
  terms : TermsIn m.dmem dv.1 ts
  le : ts.size ≤ dv.2
  ok : dv.1 ≠ 0 ∧ dv.1.toNat % 8 = 0
  cap : FW c m 272 dv.2
  ptr : FW c m 280 dv.1.toNat
  size : FW c m 288 ts.size
  stop : FW c m 8 (off tp (48 * (sBlk bs js (j + 1)).terms.size)).toNat
  b1 : FW c m 192 (blkPtr buf js (j + 1)).toNat
  b0 : FW c m 232 (blkPtr buf js j).toNat
  rbx : reg m .rbx = dv.1
  r13 : reg m .r13 = BitVec.ofNat 64 ts.size
  r14 : reg m .r14 = off tp (48 * t)

/-- **The delta of window `j` is done** (directive 2164): its terms `ts`, in the buffer `dv`. -/
structure DlEnd [Kraken.Labels] (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own1 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d1 : MachineData) (js : List Nat) (ps fb : BitVec 64 × Nat) (ft : Nat → BitVec 64 × Nat) (j : Nat) (dv : BitVec 64 × Nat)
    (ts : Array Term) (m : MachineData) : Prop where
  win : Win c bs buf own1 lines d1 js ps fb ft j (vb 48 dv) m
  terms : TermsIn m.dmem dv.1 ts
  le : ts.size ≤ dv.2
  ok : dv.1 ≠ 0 ∧ dv.1.toNat % 8 = 0
  b0 : FW c m 232 (blkPtr buf js j).toNat
  r12 : reg m .r12 = BitVec.ofNat 64 dv.2
  rbx : reg m .rbx = dv.1
  r13 : reg m .r13 = BitVec.ofNat 64 ts.size
  rdx : reg m .rdx = blkPtr buf js (j + 1)

end

public section

theorem alloc2007 : (2007, some rustAllocLabel) ∈ callsIn balanceCode 0 balanceCode.length := by decide +kernel

theorem sub_X {X A B : List (BitVec 64 × Nat)} (x : BitVec 64 × Nat) : ∀ b ∈ x :: (A ++ B), b ∈ x :: (X ++ A ++ B) := fun _ hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (by rw [List.append_assoc]; exact List.mem_append_right _ hb)

section
variable [Host] {k Sr : Nat} {c : Call} {bs : List LeafBlock} {buf ps fb dv : BitVec 64 × Nat} {T ft : Nat → BitVec 64 × Nat} {own own1 : List (BitVec 64 × Nat)} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat} {d1 m m' : MachineData} {σ' : RtState} {js : List Nat} {j : Nat}
  {R : MachineState → Prop}

/-- **The copy of block `j`'s terms is made** (2023): the first term of block `j + 1`, or the end. -/
theorem win_copied (C : GrpCtx k Sr c bs buf own1 d1 s0) (S : Src bs buf T own1 d1) (h : Win c bs buf own1 lines d1 js ps fb ft j (vb 48 dv) st.data) (hq : dv.2 = (sBlk bs js j).terms.size ∧ dv.1 ≠ 0 ∧ dv.1.toNat % 8 = 0) (ht : TermsIn st.data.dmem dv.1 (sBlk bs js j).terms)
    (w1 : FW c st.data 272 dv.2) (w2 : FW c st.data 280 dv.1.toNat) (w3 : FW c st.data 232 (blkPtr buf js j).toNat) (edx : reg st.data .rdx = blkPtr buf js (j + 1)) (ebx : reg st.data .rbx = dv.1) (e13 : reg st.data .r13 = BitVec.ofNat 64 dv.2) (hpc : st.pc = Host.addrOf (k + 2023)) (hs : Reaches s0 st)
    (next : ∀ st', Dl c bs buf own1 lines d1 js ps fb ft j (T (js.getD (j + 1) 0)).1 dv (dts (blksOf bs js) j 0) 0 st'.data → 0 < (sBlk bs js (j + 1)).terms.size → st'.pc = Host.addrOf (k + 2034) → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (done : ∀ st', DlEnd c bs buf own1 lines d1 js ps fb ft j dv (dts (blksOf bs js) j (sBlk bs js (j + 1)).terms.size) st'.data → st'.pc = Host.addrOf (k + 2164) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  have hj := h.range
  obtain ⟨σ1, hb⟩ := h.fil.held.body
  have hA := h.fil.held.src S C hj
  rw [show (blksOf bs js).getD (j + 1) default = sBlk bs js (j + 1) from rfl] at hA
  obtain ⟨b1, eb1⟩ : ∃ b1, b1 = sBlk bs js (j + 1) := ⟨_, rfl⟩
  obtain ⟨tb, etb⟩ : ∃ tb, tb = T (js.getD (j + 1) 0) := ⟨_, rfl⟩
  rw [← eb1, ← etb] at hA
  rw [← eb1, ← etb] at next
  rw [← eb1] at done
  obtain ⟨v1, v2, -⟩ := lb_words hA.at_
  have hbd := lb_bounds hA.at_
  have ed0 : dts (blksOf bs js) j 0 = (sBlk bs js j).terms := dts_zero _ _
  have up : ∀ y ∈ own1, y ∈ vb 48 dv ++ lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1) := fun y hy ↦ List.mem_append_right _ (List.mem_append_right _ hy)
  have W : Walk k c _ _ _ _ flL _ _ := walkR (i := 2023) (rsN := [(18, 88)]) (regs := [(.rdx, .ptr 1 0), (.r13, .var 19)]) (words := [⟨1, 8, 8, .var 20⟩, ⟨1, 16, 8, .var 21⟩]) (ret := 0) (al := []) (os := []) (vs := [blkPtr buf js (j + 1), BitVec.ofNat 64 dv.2, tb.1, BitVec.ofNat 64 b1.terms.size]) hE C.placed (by omega) hb hpc (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact (hA.mono up).part) (List.pairwise_singleton _ _)
    ⟨edx.trans (BitVec.add_zero _).symm, rv e13, trivial⟩ ⟨⟨rfl, by decide, (by decide : 1 ≤ 1), wv v1⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv v2⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  refine W.go flL_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [flLLf, regsAre, frsAre, atStill, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with ⟨⟨l0, l1, l2⟩, l3, l4, l5⟩ | ⟨⟨⟨l0, l1, l2⟩, l3, l4⟩, l5, l6, l7⟩
  · have hz := of_decide_eq_false (tested_eval l0 hl.2.1)
    ev at hz
    have hz : b1.terms.size = 0 := by
      have := congrArg BitVec.toNat (not_not.mp hz)
      rwa [nat64 hbd.1] at this
    obtain ⟨b2, t2, r2⟩ := W.still hl l2 (by decide)
    have he : Eqs st.data.dmem st1.data.dmem dv.1 (48 * (sBlk bs js j).terms.size) := t2.held (held_vb (b := dv) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx))) (Nat.le_of_eq hq.1.symm))
    refine done st1 ⟨h.keep b2 ⟨t2.fr, t2.own.sub (sub_X _)⟩ (by decide) (by decide) (by decide) (by decide), ?_, ?_, hq.2, t2.fw w3 (by decide) (by decide), (regIs_eval hl l4).trans var_eval, (r2 _ (by simp)).trans ebx, ?_, (regIs_eval hl l3).trans (W.ptr0 (i := 0))⟩ (at_pc hl (beq_iff_eq.mp l1)) hs1
    · rw [hz, ed0]
      exact ht.move (Eqs.moved he)
    · rw [hz, ed0, hq.1]
    · rw [hz, ed0, ← hq.1]
      exact (regIs_eval hl l5).trans var_eval
  · have hz := of_decide_eq_true (tested_eval l0 hl.2.1)
    ev at hz
    have hz : 0 < b1.terms.size := Nat.pos_of_ne_zero fun e ↦ hz (congrArg (BitVec.ofNat 64) e)
    obtain ⟨b2, t2, r2⟩ := W.still hl l2 (by decide)
    have he : Eqs st.data.dmem st1.data.dmem dv.1 (48 * (sBlk bs js j).terms.size) := t2.held (held_vb (b := dv) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx))) (Nat.le_of_eq hq.1.symm))
    have z5 := W.word hl l5 (by decide) (Nat.zero_le _)
    have z6 := W.word hl l6 (by decide) (Nat.zero_le _)
    have z7 := W.word hl l7 (by decide) (Nat.zero_le _)
    rw [W.ptr0 (i := 0)] at z6
    have e7 : (Sym.bin .add .W64 (.var 20) (m48 (.var 21))).eval (flL.envAt k (pG c.m0 [blkPtr buf js (j + 1), BitVec.ofNat 64 dv.2, tb.1, BitVec.ofNat 64 b1.terms.size]) st.data) = off tb.1 (48 * b1.terms.size) := by
      have := m48_eval (v := .var 21) (env := flL.envAt k (pG c.m0 [blkPtr buf js (j + 1), BitVec.ofNat 64 dv.2, tb.1, BitVec.ofNat 64 b1.terms.size]) st.data) (n := b1.terms.size) var_eval
      show BinOp.apply .add .W64 _ ((m48 (.var 21)).eval _) = _
      rw [this, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq]
      rfl
    have z7 : FW c st1.data 8 (off tb.1 (48 * b1.terms.size)).toNat := (congrArg (fun x : BitVec 64 ↦ FW c st1.data 8 x.toNat) e7).mp z7
    have hdv : dv.2 < 2 ^ 64 := by rw [hq.1]; exact (lb_bounds (h.fil.held.src S C (i := j) (by omega)).at_).1
    ev at z5
    rw [nat64 hdv] at z5
    refine next st1 ⟨h.keep b2 ⟨t2.fr, t2.own.sub (sub_X _)⟩ (by decide) (by decide) (by decide) (by decide), by rw [ed0]; exact ht.move (Eqs.moved he), by rw [ed0, hq.1], hq.2, t2.fw w1 (by decide) (by decide), t2.fw w2 (by decide) (by decide), by rw [ed0, ← hq.1]; exact z5,
      by rw [← eb1]; exact z7, z6, t2.fw w3 (by decide) (by decide), (r2 _ (by simp)).trans ebx, by rw [ed0, ← hq.1]; exact (regIs_eval hl l4).trans var_eval, by rw [Nat.mul_zero, off_zero]; exact (regIs_eval hl l3).trans var_eval⟩ hz (at_pc hl (beq_iff_eq.mp l1)) hs1

/-- **The start of window `j`** (1991 to 2034, or to 2164), or a refused allocation. -/
theorem win_start (C : GrpCtx k Sr c bs buf own1 d1 s0) (S : Src bs buf T own1 d1) (hL : FilLib c Sr) (h : Win c bs buf own1 lines d1 js ps fb ft j [] st.data) (hpc : st.pc = Host.addrOf (k + 1991)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (next : ∀ dv st', Dl c bs buf own1 lines d1 js ps fb ft j (T (js.getD (j + 1) 0)).1 dv (dts (blksOf bs js) j 0) 0 st'.data → 0 < (sBlk bs js (j + 1)).terms.size → st'.pc = Host.addrOf (k + 2034) → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (done : ∀ dv st', DlEnd c bs buf own1 lines d1 js ps fb ft j dv (dts (blksOf bs js) j (sBlk bs js (j + 1)).terms.size) st'.data → st'.pc = Host.addrOf (k + 2164) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  have hj := h.range
  have hjl : j < js.length := by omega
  have hlen := h.fil.held.len
  obtain ⟨σ1, hb⟩ := h.fil.held.body
  have hA := h.fil.held.src S C hjl
  rw [show (blksOf bs js).getD j default = sBlk bs js j from rfl] at hA
  obtain ⟨b, eb⟩ : ∃ b, b = sBlk bs js j := ⟨_, rfl⟩
  obtain ⟨tb, etb⟩ : ∃ tb, tb = T (js.getD j 0) := ⟨_, rfl⟩
  rw [← eb, ← etb] at hA
  obtain ⟨v1, v2, -⟩ := lb_words hA.at_
  have hbd := lb_bounds hA.at_
  have p0 := ptrs_get h.fil.held.ptrs hjl
  have p1 := ptrs_get h.fil.held.ptrs hj
  have p1' : WordAt st.data.dmem (off (off ps.1 (8 * j)) 8) 8 (blkPtr buf js (j + 1)).toNat := by rw [off_add]; exact p1
  have up : ∀ y ∈ own1, y ∈ [] ++ lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1) := fun y hy ↦ List.mem_append_right _ (List.mem_append_right _ hy)
  have hpm : (ps.1, 8 * ps.2) ∈ [] ++ lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1) := List.mem_append_right _ h.fil.held.fits
  have hpn : ∀ y ∈ own1, y ≠ (ps.1, 8 * ps.2) := fun y hy e ↦ by
    have hnd := (List.nodup_append.mp (ProverAsm.Whir.Open.own_nodup hb.call)).2.1
    rw [vb_pos (by omega)] at hnd
    exact (List.nodup_cons.mp hnd).1 (e ▸ hy)
  have hap : Apart (off ps.1 (8 * j)) 16 (blkPtr buf js j) 88 := (hA.part.apart hb (fun y hy ↦ ⟨up y hy, hpn y hy⟩) hpm (o := 8 * j) (n := 16) (by decide) (by simp only; omega)).symm
  have W : Walk k c _ _ _ _ flI _ _ := walkR (i := 1991) (rsN := [(18, 16), (19, 88)]) (regs := []) (words := [Whir.Rec.Kit.fw 104 (.ptr 1 0), ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .var 20⟩, ⟨2, 8, 8, .var 21⟩, ⟨2, 16, 8, .var 22⟩]) (ret := 2008) (al := []) (os := []) (vs := [off ps.1 (8 * j), blkPtr buf js j, blkPtr buf js (j + 1), tb.1, BitVec.ofNat 64 b.terms.size]) hE C.placed (by omega) hb hpc
    (fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨Nat.zero_lt_succ 15, _, hpm, 8 * j, rfl, show 8 * j + 16 ≤ 8 * ps.2 by omega⟩
      · obtain rfl := List.mem_singleton.mp hr
        exact (hA.mono up).part)
    (List.pairwise_cons.mpr ⟨fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact hap, List.pairwise_singleton _ _⟩) trivial
    ⟨⟨rfl, by decide, Nat.zero_le _, pw h.pair (BitVec.add_zero _)⟩, ⟨rfl, by decide, (by decide : 1 ≤ 2), pw (by rw [show adr c _ 1 0 = off ps.1 (8 * j) from off_zero _]; exact p0) (BitVec.add_zero _)⟩, ⟨rfl, by decide, (by decide : 1 ≤ 2), wv p1'⟩, ⟨rfl, by decide, (by decide : 2 ≤ 2), wv v1⟩, ⟨rfl, by decide, (by decide : 2 ≤ 2), wv v2⟩, trivial⟩
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  have en : (Sym.var 22).eval (flI.envAt k (pG c.m0 [off ps.1 (8 * j), blkPtr buf js j, blkPtr buf js (j + 1), tb.1, BitVec.ofNat 64 b.terms.size]) st.data) = BitVec.ofNat 64 b.terms.size := var_eval
  refine W.go flI_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [flILf, regsAre, frsAre, atStill, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with ⟨⟨⟨l0, l1, l2⟩, l3, l4, l5⟩, l6, l7, l8⟩ | ⟨⟨⟨l0, l1⟩, l2, l3, l4, l5, l6, l7⟩, l8⟩
  · have hz := of_decide_eq_false (tested_eval l0 hl.2.1)
    rw [en] at hz
    have hz : b.terms.size = 0 := by
      have := congrArg BitVec.toNat (not_not.mp hz)
      rwa [nat64 hbd.1] at this
    obtain ⟨b2, t2, -⟩ := W.still hl l2 (by decide)
    have z6 := W.word hl l6 (by decide) (Nat.zero_le _)
    have z7 := W.word hl l7 (by decide) (Nat.zero_le _)
    have z8 := W.word hl l8 (by decide) (Nat.zero_le _)
    rw [W.ptr0 (i := 1)] at z8
    have e13 := regIs_eval hl l5
    rw [en, hz] at e13
    exact win_copied (dv := (8#64, 0)) C S (h.keep b2 ⟨t2.fr, t2.own.sub (sub_X _)⟩ (by decide) (by decide) (by decide) (by decide)) ⟨by rw [← eb, hz], by decide, by decide⟩ (fun t ht ↦ absurd ht (by rw [← eb, hz]; exact Nat.not_lt_zero _)) z6 z7 z8 ((regIs_eval hl l4).trans var_eval) (regIs_eval hl l3) e13 (at_pc hl (beq_iff_eq.mp l1)) hs1 (next _) (done _)
  · have hz := of_decide_eq_true (tested_eval l0 hl.2.1)
    rw [en] at hz
    have hz : 0 < b.terms.size := Nat.pos_of_ne_zero fun e ↦ hz (congrArg (BitVec.ofNat 64) e)
    obtain ⟨p1, p2, b1, t1, -⟩ := W.calls hl l1 (by decide)
    have z8 := W.word hl l8 (by decide) (Nat.zero_le _)
    rw [W.ptr0 (i := 1)] at z8
    have hle := hA.le
    have htm : (tb.1, 48 * tb.2) ∈ [] ++ lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1) := up _ (hA.held _ (vb_mem (by omega)))
    have hlt := (ProverAsm.Whir.Open.own_live hb.call htm).2.2.2.1
    simp only at hlt
    refine b1.rustAlloc C.jobs hL.alloc hE (by omega) p1 p2 alloc2007 (n := 48 * b.terms.size) (by rw [regIs_eval hl l2, x48_eval en]; exact nat64 (by omega)) (by rw [regIs_eval hl l3]; rfl) (by omega) hs1 fun σ2 st2 p3 b2 t2 r2 s2 g2 ↦ ?_
    refine alloc_walk (σ2 := σ2) flJ_walk (fun own' _ hb' ↦ walkL (i := 2008) (regs := [(.rax, .var 18), (.r13, .var 19)]) (words := []) (ret := 4171) (vs := [reg st2.data .rax, BitVec.ofNat 64 b.terms.size]) hE C.placed (by omega) hb' p3 ⟨rv rfl, rv ((r2 _ rfl).trans ((regIs_eval hl l5).trans en)), trivial⟩ trivial) rfl b2 g2 s2 hR fun g3 g4 W3 lf3 st3 hlf3 hl3 hs3 ↦ ?_
    simp only [flJq, regsAre, frsAre, atStill, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hlf3
    obtain ⟨⟨⟨q1, q2⟩, q3, q4, q5⟩, q6, q7⟩ := hlf3
    obtain ⟨b3, t3, r3⟩ := W3.still hl3 q2 (by decide)
    have y6 := W3.word hl3 q6 (by decide) (Nat.zero_le _)
    have y7 := W3.word hl3 q7 (by decide) (Nat.zero_le _)
    have q3 := (regIs_eval hl3 q3).trans var_eval
    have q4 := (regIs_eval hl3 q4).trans var_eval
    have q5 := (regIs_eval hl3 q5).trans var_eval
    ev at y6 y7 q3 q4 q5
    rw [nat64 hbd.1] at y6
    obtain ⟨y, ey⟩ : ∃ y, y = reg st2.data .rax := ⟨_, rfl⟩
    rw [← ey] at b3 t3 y7 q3 q4
    have g3' : y ≠ 0 := by rw [ey]; exact g3
    have g4' : y.toNat % 8 = 0 := by rw [ey]; exact g4
    have r13 : ∀ r ∈ [Reg64.r12, .r14, .r15], reg st3.data r = reg st1.data r := fun r hr ↦ (r3 r hr).trans (r2 r (by revert r; decide))
    have t13 : Stay c [(0, 0), (232, 240), (272, 288)] ((balancePs c.m0, 288) :: ([] ++ lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1))) st.data st3.data :=
      ((⟨t1.fr.mono (by decide), t1.own⟩ : Stay c [(0, 0), (232, 240), (272, 288)] _ _ _).more t2 (fun _ h ↦ h) (by decide)).more t3 (sub_cons [_] _) (by decide)
    have hsrc : TermsIn st3.data.dmem tb.1 b.terms := TermsIn.move hA.at_.1.2 (Eqs.moved (t13.held (.inr ⟨_, List.mem_cons_of_mem _ htm, rfl, by simp only; omega⟩)))
    refine copy_terms C hL flG_walk2 (by decide) b3 (p := tb.1) (N := tb.2) htm hle hz q3 ((r13 _ (by simp)).trans ((regIs_eval hl l4).trans var_eval)) ((r13 _ (by simp)).trans ((regIs_eval hl l6).trans (x48_eval en))) hsrc (at_pc hl3 (beq_iff_eq.mp q1)) hs3 fun st4 p4 b4 t4 r4 ht4 s4 ↦ ?_
    have W5 : Walk k c _ _ _ _ flK _ _ := walkL (i := 2017) (regs := [(.r15, .var 18)]) (words := []) (ret := 0) (vs := [blkPtr buf js (j + 1)]) hE C.placed (by omega) b4 p4 ⟨rv ((r4 _ (by simp)).trans ((r13 _ (by simp)).trans ((regIs_eval hl l7).trans var_eval))), trivial⟩ trivial
    refine W5.go flK_walk s4 fun lf5 st5 hlf5 hl5 hs5 ↦ ?_
    simp only [flKLf, atStill, Bool.and_eq_true] at hlf5
    obtain ⟨⟨u1, u2⟩, u3⟩ := hlf5
    obtain ⟨b5, t5, r5⟩ := W5.still hl5 u2 (by decide)
    have t := (t13.more t4 (fun _ h ↦ h) (by decide)).more t5 (sub_cons [_] _) (by decide)
    have evb : vb 48 (y, b.terms.size) = [(y, 48 * b.terms.size)] := vb_pos (by simp only; omega)
    have b5' : Body c σ2 lines (vb 48 (y, b.terms.size) ++ lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1)) 0 st5.data := by rw [evb]; exact b5
    have fr5 : ∀ {o v : Nat}, FW c st3.data o v → o + 8 ≤ 2528 → FW c st5.data o v := fun hw ho ↦ t5.fw (t4.fw hw rfl ho) rfl ho
    exact win_copied (dv := (y, b.terms.size)) C S (h.keep b5' ⟨t.fr, t.own.sub (sub_X _)⟩ (by decide) (by decide) (by decide) (by decide)) ⟨by rw [← eb], g3', g4'⟩ (by rw [← eb]; exact ht4.move (Eqs.moved (t5.held (.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, Nat.le_refl _⟩))))
      (fr5 y6 (by decide)) (fr5 y7 (by decide)) (fr5 (t3.fw (t2.fw z8 rfl (by decide)) (by decide) (by decide)) (by decide)) ((regIs_eval hl5 u3).trans var_eval) ((r5 _ (by simp)).trans ((r4 _ (by simp)).trans q4)) ((r5 _ (by simp)).trans ((r4 _ (by simp)).trans q5)) (at_pc hl5 (beq_iff_eq.mp u1)) hs5 (next _) (done _)

end

#guard_axioms win_start

end

end ProverAsm.Bus.X64.Balance.CutState
