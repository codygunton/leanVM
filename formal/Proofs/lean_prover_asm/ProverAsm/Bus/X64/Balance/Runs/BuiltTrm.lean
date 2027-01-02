module

public import ProverAsm.Bus.X64.Balance.Runs.BuiltBlk
import all ProverAsm.Bus.X64.Balance.AtPoint
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The coordinates of a block in `leaf::prove_balance` (directives 1105 to 1138)

`crd_step`: a coordinate, by a call of `push_terms`: to the next one, past the last (1138), or a refused allocation. `crd_all`: all coordinates of the block.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Contract.Bus.Callees (TermsAt pushTermsLabel)
open ProverAsm.Bus.X64.Balance.Decompose (push pull sideBlks sideLay sideBeta)
open ProverAsm.Whir.Rec.Kit
open LeanVM.Parameters (E)
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Model.Bus.Stages

public section


theorem push_call : (1118, some pushTermsLabel) ∈ callsIn balanceCode 0 balanceCode.length := by decide +kernel

theorem push_callee : pushTermsLabel ∈ balanceCallees := by
  unfold balanceCallees
  rw [List.mem_dedup, List.mem_filter]
  exact ⟨List.mem_filterMap.mpr ⟨_, push_call, rfl⟩, by decide +kernel⟩

theorem last_add (i : Nat) : BitVec.ofNat 64 (2 ^ 64 - 1) + BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i := by
  rw [← BitVec.ofNat_add, show 2 ^ 64 - 1 + (i + 1) = 2 ^ 64 + i by omega]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_left]

section
variable [Host] {k Sr : Nat} {c : Call} {F : Fix} {s : BusState} {sp : Sponge} {lines : Nat → BitVec 64 × Nat} {cols : BitVec 64} {buf tb : BitVec 64 × Nat} {T : Nat → BitVec 64 × Nat} {l b i : Nat} {s0 st st2 : MachineState} {m m' : MachineData} {R : MachineState → Prop} {σ' : RtState}

omit [Host] in
/-- A coordinate of a side's block has height at most 1. -/
theorem height_blk (hl : l < 3) (hb : b < (sideBlks c.a l).length) (hi : i < (blkAt c.a l b).coords.length) : (toLC (blkAt c.a l b).coords[i]).height ≤ 1 := by
  refine ProverAsm.Bus.X64.Balance.height_sides c.a.L (bs := sideBlks c.a l) ?_ _ (blkAt_mem hb) _ (List.getElem_mem hi)
  match l, hl with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr rfl)

/-- **Coordinate `i`** (1105 to 1105 or 1138), or a refused allocation. -/
theorem crd_step (C : BltLib k Sr c s0) (hl : l < 3) (h : CrdAt c F s sp lines cols buf T l b i tb st.data) (hpc : st.pc = Host.addrOf (k + 1105)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (next : ∀ tb st2, CrdAt c F s sp lines cols buf T l b (i + 1) tb st2.data → st2.pc = Host.addrOf (k + 1105) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2)
    (done : ∀ tb st2, TrmEnd c F s sp lines cols buf T l b tb st2.data → st2.pc = Host.addrOf (k + 1138) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨σ1, hB⟩ := h.trm.blk.blt.glob.base
  have hb : Body c σ1 lines (bltOwn c F cols buf T (front c.a s l b).length (vb 48 tb)) 0 st.data := hB.body
  have hr := h.trm.blk.range
  have hn := side_len hE.call.inputs.bounded hl
  have hco := coords_le hE.call.inputs.bounded hl hr
  have hcl := cols_len hE.call.honest
  have hi := h.range
  obtain ⟨-, i3⟩ : True ∧ stackArg c.m0 3 = c.a.cols.length := ⟨trivial, hE.call.inputs.inputsAt.2.2.2.2.2.2.2.1⟩
  obtain ⟨-, -, hwE, hwl⟩ := hB.sides.weights l hl
  have hwE' := es_get (i := i) (by rw [hwl]; omega) hwE.2
  obtain ⟨w, ew⟩ : ∃ w, w = (Decompose.sideW s.w l)[i]'(by rw [hwl]; omega) := ⟨_, rfl⟩
  rw [← ew] at hwE'
  have hwm : (F.sideW l, 384) ∈ bltOwn c F cols buf T (front c.a s l b).length (vb 48 tb) := own_blocks _ (by
    unfold Fix.sideW Fix.blocks Fix.blocks0
    split <;> simp)
  have P : PartOf (bltOwn c F cols buf T (front c.a s l b).length (vb 48 tb)) (off (F.sideW l) (24 * i), 24) := ⟨Nat.zero_lt_succ 23, _, hwm, 24 * i, rfl, by simp only; omega⟩
  have q0 := wd_at hwE' (t := 0) (by decide)
  have q1 := wd_at hwE' (t := 1) (by decide)
  have q2 := wd_at hwE' (t := 2) (by decide)
  have W : Walk k c _ _ _ _ bkE _ _ := walkR (i := 1105) (ret := 1119) (rsN := [(18, 24)]) (vs := [off (F.sideW l) (24 * i), BitVec.ofNat 64 (2 ^ 64 - 1) + BitVec.ofNat 64 i, off (coordPtr c l b) (32 * i), BitVec.ofNat 64 c.a.cols.length, wdOf st.data.dmem (off (F.sideW l) (24 * i)) 0, wdOf st.data.dmem (off (F.sideW l) (24 * i)) 1, wdOf st.data.dmem (off (F.sideW l) (24 * i)) 2])
    (regs := [(.rbx, .var 19), (.r12, .lit 16), (.r13, .ptr 1 0), (.r14, .var 20)]) (words := [Whir.Rec.Kit.fw 2480 (.var 21), ⟨1, 0, 8, .var 22⟩, ⟨1, 8, 8, .var 23⟩, ⟨1, 16, 8, .var 24⟩]) (al := []) (os := [272])
    hE C.placed (by omega) hb hpc (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact P) (List.pairwise_singleton _ _) ⟨rv h.rbx, h.trm.blk.r12.trans lit_eval.symm, h.r13.trans (BitVec.add_zero _).symm, rv h.r14, trivial⟩
    ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn (by rw [← i3]; exact hb.argW hE (i := 3) (by decide) (by decide)))⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv q0⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv q1⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv q2⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (by decide)
  generalize hv : [off (F.sideW l) (24 * i), BitVec.ofNat 64 (2 ^ 64 - 1) + BitVec.ofNat 64 i, off (coordPtr c l b) (32 * i), BitVec.ofNat 64 c.a.cols.length, wdOf st.data.dmem (off (F.sideW l) (24 * i)) 0, wdOf st.data.dmem (off (F.sideW l) (24 * i)) 1, wdOf st.data.dmem (off (F.sideW l) (24 * i)) 2] = vs at W
  have v : ∀ {j : Nat} {x : BitVec 64}, pG c.m0 vs j = x → (Sym.var j).eval (bkE.envAt k (pG c.m0 vs) st.data) = x := fun h ↦ var_eval.trans h
  have v20 := v (j := 20) (x := off (coordPtr c l b) (32 * i)) (by rw [← hv]; rfl)
  have v21 := v (j := 21) (x := BitVec.ofNat 64 c.a.cols.length) (by rw [← hv]; rfl)
  have ei : (plus (.var 19) (.lit 1)).eval (bkE.envAt k (pG c.m0 vs) st.data) = BitVec.ofNat 64 i := by
    rw [plus_eval, v (j := 19) (x := BitVec.ofNat 64 (2 ^ 64 - 1) + BitVec.ofNat 64 i) (by rw [← hv]; rfl), lit_eval, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact last_add i
  refine W.go bkE_walk hs fun lf st2 hlf hll hs2 ↦ ?_
  have g : ∀ {o : Nat} {x : Sym} {y : BitVec 64}, frIs bkE o x lf = true → x.eval (bkE.envAt k (pG c.m0 vs) st.data) = y → FW c st2.data o y.toNat := fun h e ↦ by
    have := W.word hll h (by omega) (Nat.zero_le _)
    rw [e] at this
    exact this
  simp only [bkELf, Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with h1 | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩, l7⟩, l8⟩, l9⟩, l10⟩, w0⟩, w1⟩, w2⟩
  · have := eq_true (has_eval h1 hll.2.1)
    rw [ei, lit_eval] at this
    have := congrArg BitVec.toNat this
    rw [nat64 (by decide), nat64 (by omega)] at this
    omega
  obtain ⟨p1, p2, b2, t2, r2⟩ := W.calls hll l1 (by decide)
  have tW : BytesAt st2.data.dmem (bf c.m0 272) w.toBytes := wd_moved hwE' fun t ht ↦ by
    rw [bf_off]
    obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    · exact g w0 (v (by rw [← hv]; rfl))
    · exact g w1 (v (by rw [← hv]; rfl))
    · exact g w2 (v (by rw [← hv]; rfl))
  have hdi := (regIs_eval hll l2).trans v20
  have hfine := coords_fine hE.call.inputs.built hl hr _ (List.getElem_mem hi)
  have hsz := terms_size hE.call.inputs.built s hl hr i (by omega)
  have hcw : NoWrap (off (coordPtr c l b) (32 * i)) 32 := by
    have := (blk_data hE hl hr (d := c.m0.dmem) fun _ _ ↦ rfl).2.2.2.2.1
    unfold NoWrap at this ⊢
    rw [show (off (coordPtr c l b) (32 * i)).toNat = _ from toNat_add_ofNat _ _ (by omega)]
    omega
  have eT : Eqs st.data.dmem st2.data.dmem (bf c.m0 1392) 24 := t2.eqs (by decide) (by decide)
  have tC : UsizeAt st2.data.dmem (bf c.m0 1392) tb.2 := (eT.mono (by decide)).usize h.trm.cap
  have tT : TermsAt st2.data.dmem (bf c.m0 1392) tb.1 (termsOf c.a s l b i).1 := by
    obtain ⟨⟨cap, u0, u1, u2, hc⟩, hT⟩ := h.trm.terms
    have hc' : cap = tb.2 := by rw [← usize_word u0, usize_word h.trm.cap]
    refine ⟨eT.vec ⟨cap, u0, u1, u2, hc⟩, TermsIn.move hT (Eqs.moved (t2.held (held_vb (b := tb) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (bltOwn_add.mem_iff.mpr (List.mem_append_left _ hx))) (by omega))))⟩
  refine Body.pushTerms (co := toLC (blkAt c.a l b).coords[i]) (w := w) (x := (termsOf c.a s l b i).2) (ts := (termsOf c.a s l b i).1) (tb := tb) (pub := c.a.cols.length) (R' := bltOwn c F cols buf T (front c.a s l b).length []) C.jobs push_callee C.push hE (b2.perm bltOwn_add.symm) (by omega) (height_blk hl hr hi) p1
    (fun d hd ↦ by rw [hdi]; exact coordAt_toLC _ (blk_coords_get hi (blk_data hE hl hr hd).2.2.2.2.2)) (by rw [hdi]; exact hcw) ((regIs_eval hll l3).trans (W.frP _)) (by rw [(regIs_eval hll l4).trans v21]; exact nat64 (by omega)) ((regIs_eval hll l5).trans (W.frP _)) ((regIs_eval hll l6).trans (W.frP _)) tW
    ((t2.eqs (o := 2080) (n := 24) (by decide) (by decide)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) h.trm.const) (fun x hx ↦ by have := hfine.2 x hx; omega) tT tC (by have := hfine.1.pieces 0; unfold ProverAsm.Bus.X64.LeafFns.PushTermsFit; omega) hs2 hR fun σ3 tb' st3 p3 b3 t3 r3 T1 T2 k1 s3 ↦ ?_
  have sub : ∀ y ∈ (balancePs c.m0, 288) :: bltOwn c F cols buf T (front c.a s l b).length [], y ∈ (balancePs c.m0, 288) :: bltOwn c F cols buf T (front c.a s l b).length (vb 48 tb) := fun y hy ↦
    (List.mem_cons.mp hy).elim (fun e ↦ e ▸ List.mem_cons_self) fun hy ↦ List.mem_cons_of_mem _ (bltOwn_add.mem_iff.mpr (List.mem_append_right _ hy))
  have t13 : Stay c ((1392, 1416) :: (2080, 2104) :: frOf bkELim) ((balancePs c.m0, 288) :: bltOwn c F cols buf T (front c.a s l b).length []) st.data st3.data := Stay.more ⟨t2.fr.mono (by decide), t2.own.sub sub⟩ t3 (fun _ h ↦ h) (by decide)
  have b3' := b3.perm (bltOwn_add (X := vb 48 tb'))
  have K3 := h.trm.blk.keep C b3' t13 (by decide) ((r3 _ rfl).trans ((regIs_eval hll l8).trans (lit_eval.trans h.trm.blk.r12.symm))) ((r3 _ rfl).trans (r2 _ (by simp)))
  rw [Prod.mk.eta, ew, ← List.getD_eq_getElem _ 0, ← termsOf_succ c.a s l b hi] at T1 k1
  have w32 := t13.fw h.trm.w32 (by decide) (by decide)
  have w144 := t13.fw h.trm.w144 (by decide) (by decide)
  have e14 := (r3 _ (by rfl : calleeSaved .r14 = true)).trans ((regIs_eval hll l10).trans v20)
  have e13 : reg st3.data .r13 = off (F.sideW l) (24 * i) := (r3 _ rfl).trans ((regIs_eval hll l9).trans ((W.ptr0 (i := 0)).trans (by rw [← hv]; rfl)))
  have ebx := (r3 _ (by rfl : calleeSaved .rbx = true)).trans ((regIs_eval hll l7).trans ei)
  have e15 : reg st3.data .r15 = BitVec.ofNat 64 (32 * ((blkAt c.a l b).coords.length - i)) := (r3 _ rfl).trans ((r2 _ (by simp)).trans h.r15)
  -- 1119: the next coordinate, or the last was made
  obtain ⟨n, en⟩ : ∃ n, n = (blkAt c.a l b).coords.length := ⟨_, rfl⟩
  rw [← en] at e15 hi hco
  obtain ⟨σ4, hB4⟩ := K3.blt.glob.base
  have w5 := (off_entry (b := b) hl hB4.words0 hr (own := bltOwn c F cols buf T (front c.a s l b).length []) own_blocks).2.2.2
  have W5 : Walk k c _ _ _ _ (bkF l) _ _ := walkL (i := 1119) (ret := 0) (regs := [(.r14, .var 18), (.r15, .var 19), (.r13, .var 20), (.rbp, .var 21)]) (words := [Whir.Rec.Kit.fw 64 (frP (1296 + 32 * l)), Whir.Rec.Kit.fw (1312 + 32 * l) (.var 22)])
    (vs := [off (coordPtr c l b) (32 * i), BitVec.ofNat 64 (32 * (n - i)), off (F.sideW l) (24 * i), BitVec.ofNat 64 b, BitVec.ofNat 64 (sideBlks c.a l).length]) hE C.placed (by omega) b3' (p3.trans p2) ⟨rv e14, rv e15, rv e13, rv K3.rbp, trivial⟩
    ⟨⟨rfl, (by decide : 8 ≤ 64 + 8 + 8 * 0), Nat.zero_le _, pw K3.side.w64 (frP_ev rfl)⟩, ⟨rfl, by show 8 ≤ 1312 + 32 * l + 8 + 8 * 0; omega, Nat.zero_le _, wv (wn w5)⟩, trivial⟩
  generalize hv' : [off (coordPtr c l b) (32 * i), BitVec.ofNat 64 (32 * (n - i)), off (F.sideW l) (24 * i), BitVec.ofNat 64 b, BitVec.ofNat 64 (sideBlks c.a l).length] = vs' at W5
  have v' : ∀ {j : Nat} {x : BitVec 64}, pG c.m0 vs' j = x → (Sym.var j).eval ((bkF l).envAt k (pG c.m0 vs') st3.data) = x := fun h ↦ var_eval.trans h
  have u18 := v' (j := 18) (x := off (coordPtr c l b) (32 * i)) (by rw [← hv']; rfl)
  have u19 := v' (j := 19) (x := BitVec.ofNat 64 (32 * (n - i))) (by rw [← hv']; rfl)
  have u20 := v' (j := 20) (x := off (F.sideW l) (24 * i)) (by rw [← hv']; rfl)
  have u21 := v' (j := 21) (x := BitVec.ofNat 64 b) (by rw [← hv']; rfl)
  have u22 := v' (j := 22) (x := BitVec.ofNat 64 (sideBlks c.a l).length) (by rw [← hv']; rfl)
  have el : leftS.eval ((bkF l).envAt k (pG c.m0 vs') st3.data) = BitVec.ofNat 64 (32 * (n - (i + 1))) := by
    rw [leftS, plus_eval, lit_eval, u19]
    refine (ofNat_neg (q := 32) (by omega) (by decide)).trans ?_
    congr 1
    omega
  refine W5.go (bkF_walk l hl) s3 fun lf5 st5 hlf5 hl5 hs5 ↦ ?_
  have end5 : ∀ ks, still [] ks lf5 = true → Reg64.r12 ∈ ks → regIs lf5 .rbp (.var 21) = true → ∀ j, j = i + 1 → TrmAt c F s sp lines cols buf T l b j tb' st5.data ∧ ∀ r ∈ ks, reg st5.data r = reg st3.data r := fun ks hk h12 hp j hj ↦ by
    subst hj
    obtain ⟨b5, t5, r5⟩ := W5.still hl5 hk (by decide)
    have e5 : Eqs st3.data.dmem st5.data.dmem (bf c.m0 1392) 24 := t5.eqs rfl (by decide)
    have sub' : ∀ y ∈ (balancePs c.m0, 288) :: bltOwn c F cols buf T (front c.a s l b).length [], y ∈ (balancePs c.m0, 288) :: bltOwn c F cols buf T (front c.a s l b).length (vb 48 tb') := fun y hy ↦
      (List.mem_cons.mp hy).elim (fun e ↦ e ▸ List.mem_cons_self) fun hy ↦ List.mem_cons_of_mem _ (bltOwn_add.mem_iff.mpr (List.mem_append_right _ hy))
    refine ⟨⟨K3.keep C b5 ⟨t5.fr, t5.own.sub sub'⟩ (by decide) (r5 _ h12) ((regIs_eval hl5 hp).trans (u21.trans K3.rbp.symm)), t5.fw w32 rfl (by decide), t5.fw w144 rfl (by decide), ?_, (e5.mono (by decide)).usize T2, (t5.eqs (o := 2080) (n := 24) rfl (by decide)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) k1⟩, r5⟩
    obtain ⟨⟨cap, u0, u1, u2, hc⟩, hT⟩ := T1
    have hc' : cap = tb'.2 := by rw [← usize_word u0, usize_word T2]
    exact ⟨e5.vec ⟨cap, u0, u1, u2, hc⟩, TermsIn.move hT (Eqs.moved (t5.held (held_vb (b := tb') (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (bltOwn_add.mem_iff.mpr (List.mem_append_left _ hx))) (by omega))))⟩
  simp only [bkFLf, atStill, Bool.or_eq_true, Bool.and_eq_true] at hlf5
  rcases hlf5 with (h1 | ⟨⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩, m7⟩) | ⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩
  · have := lt_false (has_eval h1 hl5.2.1)
    rw [u21, u22, nat64 (by omega), nat64 (by omega)] at this
    exact absurd hr this
  · have hz := of_decide_eq_true (tested_eval m3 hl5.2.1)
    rw [el] at hz
    have hz : i + 1 < n := by
      rcases Nat.lt_or_ge (i + 1) n with h | h
      · exact h
      · exact absurd (by rw [show 32 * (n - (i + 1)) = 0 by omega]; rfl) hz
    obtain ⟨tr, r5⟩ := end5 _ m2 (by simp) m4 _ rfl
    refine next tb' st5 ⟨tr, by rw [← en]; exact hz, ((r5 _ (by simp)).trans ebx).trans (last_add i).symm, ?_, ?_, by rw [← en]; exact (regIs_eval hl5 m7).trans el⟩ (at_pc hl5 (beq_iff_eq.mp m1)) hs5
    · rw [regIs_eval hl5 m5, plus_eval, u20, lit_eval, BitVec.add_comm, ← off, off_add]; rfl
    · rw [regIs_eval hl5 m6, plus_eval, u18, lit_eval, BitVec.add_comm, ← off, off_add]; rfl
  · have hz := not_not.mp (of_decide_eq_false (tested_eval m3 hl5.2.1))
    rw [el] at hz
    have hz : i + 1 = n := by
      have := congrArg BitVec.toNat hz
      have this : 32 * (n - (i + 1)) = 0 := by rw [nat64 (by omega)] at this; exact this
      omega
    obtain ⟨tr, -⟩ := end5 _ m2 (by simp) m4 n hz.symm
    rw [en] at tr
    exact done tb' st5 ⟨tr, (regIs_eval hl5 m5).trans (W5.frP _)⟩ (at_pc hl5 (beq_iff_eq.mp m1)) hs5

/-- **All coordinates of block `b`** (1105 to 1138), or a refused allocation. -/
theorem crd_all (C : BltLib k Sr c s0) (hl : l < 3) (hR : ∀ st', BalanceRefused k s0 st' → R st') (done : ∀ tb st2, TrmEnd c F s sp lines cols buf T l b tb st2.data → st2.pc = Host.addrOf (k + 1138) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) :
    ∀ n i tb st, n = (blkAt c.a l b).coords.length - i → CrdAt c F s sp lines cols buf T l b i tb st.data → st.pc = Host.addrOf (k + 1105) → Reaches s0 st → Eventually (step1 Host.exe) R st
  | 0, _, _, _, e, h, _, _ => absurd h.range (by omega)
  | n + 1, _, _, _, e, h, hpc, hs => crd_step C hl h hpc hs hR (fun tb st2 h2 p2 s2 ↦ crd_all C hl hR done n _ tb st2 (by omega) h2 p2 s2) done

end

#guard_axioms crd_all

end

end ProverAsm.Bus.X64.Balance.CutState
