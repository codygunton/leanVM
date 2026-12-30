module

public import ProverX64V3Clmul.Hints.Dlog.Outer
public import ProverX64V3Clmul.Hints.Find.Ends

/-!
# `bounded_dlog`'s setup and return

- `setup`: `b1` and `b7` from a state with the table built (`DlogTableAt … (some h)`): the giant
  steps' count `maxGiant nbits`, the baby table's index (`idxOf`, in memory: `Co.At`), the giant
  step in XMM0, `27` in XMM1, the lookup in XMM2, `a = 0`, at the loop's head `b10`.
- `exit17`: `b17`: the tag word and `0` at `out`, the pops and `ret` to the caller, the
  callee-saved registers restored (`DPushed`).

`E` is the entry's RSP; the frame is the 56 bytes from `E - 48` (`frameEnv m0 _ 48`).
-/

namespace ProverX64V3Clmul.Hints.DlogProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Execute.HintsBoundedDlog
open ProverX64V3Clmul.Runtime ProverAsm.Model.Hints LeanVM.Parameters ProverX64V3Clmul.Hints
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Calib
open ProverX64V3Clmul.Hints.FindProof (Co Co.At CoRd kOf load_eq_wordOf add_ofNat_add')
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt inRange_num toNat_sub_of_le)
open ProverAsm.Runtime.LibcWitness (load_of_wordAt)

@[expose] public section

/-- The baby table's index, in the blocks `h`, as the loop reads it. -/
def idxOf (h : GPowHdr) : Co :=
  ⟨babyTable.index, Nat.log2 babyTable.index.slots.size, h.index.slots, h.index.tags⟩

/-- The giant step's word. -/
abbrev giantW : BitVec 64 := giantStep.lane.toBitVec

/-- **The frame of `bounded_dlog` in `d`**, from the entry `m0`: the five callee-saved registers
pushed below the return address, which is kept. -/
structure DPushed (m0 : MachineData) (d : DataMem) : Prop where
  rbx : WordAt d (stackBelow m0 48 + BitVec.ofNat 64 8) 8 (reg m0 .rbx).toNat
  r12 : WordAt d (stackBelow m0 48 + BitVec.ofNat 64 16) 8 (reg m0 .r12).toNat
  r14 : WordAt d (stackBelow m0 48 + BitVec.ofNat 64 24) 8 (reg m0 .r14).toNat
  r15 : WordAt d (stackBelow m0 48 + BitVec.ofNat 64 32) 8 (reg m0 .r15).toNat
  rbp : WordAt d (stackBelow m0 48 + BitVec.ofNat 64 40) 8 (reg m0 .rbp).toNat
  ret : ∀ j < 8, d.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)

end

/-! ## The lookup's bytes -/

public section

/-- The lookup's 16 bytes are its two words. -/
theorem spill_words {d : DataMem} {a : BitVec 64} (h : BytesAt d a Field.Inv.spillBytes) :
    WordAt d a 8 Field.Inv.spillLo ∧ WordAt d (a + 8#64) 8 Field.Inv.spillHi := by
  refine ⟨ProverAsm.Runtime.wordAt_of_digits (by decide) fun i hi ↦ ?_,
    ProverAsm.Runtime.wordAt_of_digits (by decide) fun i hi ↦ ?_⟩
  · rw [h i (by simp [Field.Inv.spillBytes]; omega)]
    interval_cases i <;> rfl
  · rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
      h (8 + i) (by simp [Field.Inv.spillBytes]; omega)]
    interval_cases i <;> rfl

/-- `babyTable` is sound. -/
theorem babyTable_inv : babyTable.Inv := by
  rw [babyTable_def]
  exact (GPow.dense_spec (by decide)).1

/-- The blocks of the table built hold bytes. -/
theorem _root_.ProverX64V3Clmul.Hints.TableBuilt.blocks_pos [Kraken.Labels] {σ : RtState}
    {d : DataMem} {g : GPowHdr} (h : TableBuilt σ d g) {b : Region} (hb : b ∈ g.blocks babyTable) :
    0 < b.2 :=
  h.1.blocks_pos babyTable_inv hb

end

/-! ## The setup -/

public section

variable [Host] {C : RunCfg} {k : Nat}

/-- **`b1` and `b7`**: from `b1` with the table built, at the loop's head `b10` with the baby
table's index in memory, `a = 0` and `y = x`. -/
theorem setup (hp : Placed code k) (hC : C.Ok) {σ : RtState} {h : GPowHdr} {st : MachineState}
    {R : MachineState → Prop} {sp out s x nb : BitVec 64} (hpc : st.pc = Host.addrOf (k + b1Offset))
    (hrsp : reg st.data .rsp = sp) (hrdi : reg st.data .rdi = out) (hrsi : reg st.data .rsi = x)
    (hrdx : reg st.data .rdx = nb) (hr13 : reg st.data .r13 = s) (hdf : st.data.df = false)
    {V : TableView} {Sc : Nat} (T : TableRun C V Sc) (hTnw : NoWrap (addrOf tableLabel) tableBytes) (htab : TabSeen V σ st.data.dmem h) (hrt : RtAt C.rt σ st.data.dmem)
    (hlr : ∀ i < 16, ∀ d, C.Rd d (addrOf lookupL + BitVec.ofNat 64 i))
    (hlk : BytesAt st.data.dmem (addrOf lookupL) Field.Inv.spillBytes)
    (hal : (addrOf lookupL).toNat % 16 = 0) (hlnw : NoWrap (addrOf lookupL) 16)
    (hlap : Apart (addrOf lookupL) 16 (addrOf tableLabel) tableBytes)
    (cont : ∀ st', DIn k (idxOf h) sp out (BitVec.ofNat 64 (maxGiant (nb.setWidth 32).toNat)) s
      giantW st.data.dmem b10Offset st' → (idxOf h).At st.data.dmem → CoRd C (idxOf h) st.data.dmem →
      reg st'.data .r14 = BitVec.ofNat 64 0 → reg st'.data .rsi = x →
      Eventually C.tr R st') :
    Eventually C.tr R st := by
  have hTr := T.rd htab hrt
  obtain ⟨-, hTmap, -, hg, hgiant, -, hdis, -⟩ := htab
  set T0 := addrOf tableLabel with hT
  set L := addrOf lookupL with hL
  have hinv := babyTable_inv
  obtain ⟨e, he0, hn⟩ := hinv.index_wf.pow
  set n := babyTable.index.slots.size with hndef
  have hlog : Nat.log2 n = e := by rw [hn, Nat.log2_two_pow]
  have hslnw : NoWrap h.index.slots (16 * n) :=
    hdis.1 (h.index.slots, 16 * n) (by simp [GPowHdr.blocks, IndexHdr.blocks, hndef])
  have htgnw : NoWrap h.index.tags n :=
    hdis.1 (h.index.tags, n) (by simp [GPowHdr.blocks, IndexHdr.blocks, hndef])
  have hco : (idxOf h).At st.data.dmem := Co.At.of_indexAt hg.2.2.2.1 hinv.index_wf hslnw htgnw
  have hcr : CoRd C (idxOf h) st.data.dmem := ⟨fun i hi ↦ hTr _ (.inr ⟨h, rfl, (h.index.tags, n), by
      simp [GPowHdr.blocks, IndexHdr.blocks, hndef], inRange_off0 hi⟩), fun i hi ↦ hTr _ (.inr ⟨h, rfl, (h.index.slots, 16 * n), by
      simp [GPowHdr.blocks, IndexHdr.blocks, hndef], inRange_off0 hi⟩)⟩
  have hn2 : 2 ≤ n := hco.n_pos
  have hnlt : n < 2 ^ 64 := by have : n ≤ 2 ^ 60 := hco.n_le; omega
  have he64 : e < 64 := by
    have := hco.e_lt
    have h' : (idxOf h).e = e := hlog
    omega
  obtain ⟨⟨-, hsp, hsl, -⟩, ⟨-, htp, htl, -⟩, -, -, -, -⟩ := hg.2.2.2.1
  rw [add_ofNat_add'] at hsp hsl htp htl
  rw [add_ofNat_add'] at htp htl
  -- `b1`.
  set env1 := Env.ofMachine st.data [(T0, tableBytes)] with henv1
  have hwf1 : env1.WF := Env.wf_of ⟨⟨hTmap, hTnw⟩, trivial⟩ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
  have hm1 : Match env1 tabS st.data := match_ofMachine ⟨rfl, trivial⟩ trivial ⟨rfl, trivial⟩ trivial trivial
  have l40 : env1.load 0 40 8 = BitVec.ofNat 64 n := load_of_wordAt hsl
  have l56 : env1.load 0 56 8 = h.index.tags := by
    rw [load_of_wordAt htp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l64 : env1.load 0 64 8 = BitVec.ofNat 64 n := load_of_wordAt htl
  have l648 : env1.load 0 648 8 = giantW := by
    rw [load_of_wordAt hgiant, ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine run_blkRo hC [0] (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) p1_ro hwf1 rfl
    (.cons (.of_rd (by decide) fun i hi ↦ hTr _ (.inl (inRange_off0 hi))) .nil)
    (fun _ h ↦ by rw [p1_exit] at h; cases h) hpc hm1 fun st1 hm1' hpc1 hdf1 ↦ ?_
  rw [p1_exit] at hpc1
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low, Width.bits, BitVec.setWidth_eq, l40] at hpc1
  have hc : ((BitVec.ofNat 64 n).ult (1#64)) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt]
    simp; omega
  simp only [hc, Bool.not_false, ↓reduceIte] at hpc1
  rw [hp.label label_3_at, label_3_eq] at hpc1
  obtain ⟨hrax1, hrbx1, hrdx1, hr81, hr91, hr111, hk1⟩ := p1_regs
  have hd1 : st1.data.dmem = st.data.dmem := hm1'.dmem_eq hwf1 p1_mem
  have r1 : ∀ r v, p1.out.reg r = some v → reg st1.data r = v.eval env1 :=
    fun r v hv ↦ hm1'.regs r v hv
  have hg1 : lane64 (st1.data.zmms.get512 .mm0) 0 = giantW := by
    rw [hm1'.vregs .mm0 _ p1_mm0 0 (by decide)]
    exact l648
  -- `b7`.
  set env7 := Env.ofMachine st1.data [(T0, tableBytes), (L, 16)] with henv7
  have hwf7 : env7.WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ by rw [Env.ofMachine_mem0, hd1]; exact hTmap i hi, hTnw⟩,
      ⟨fun i hi ↦ by rw [Env.ofMachine_mem0, hd1, hlk i (by simp [Field.Inv.spillBytes]; omega)]; rfl,
        hlnw⟩, trivial⟩ (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    rw [List.mem_singleton] at he; subst he
    exact hlap.symm
  have hm7' : Match env7 (init [664, 16] [] [(tableL, 0), (lookupL, 1)] [alignFact 1 16]) st1.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ trivial ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial
    show ((BinOp.apply .and .W64 (L + BitVec.ofInt 64 0) (BitVec.ofNat 64 15))).toNat < 1
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp
    omega
  have hm7 : Match env7 setS st1.data := hm7'.withVReg .mm0 (vecOk_atoms _)
  have hpc1' : st1.pc = Host.addrOf (k + b7Offset) := hpc1
  refine run_blkRo hC [0, 1] (b7_in_code.trans hp.1 (List.cons_ne_nil _ _)) p7_ro hwf7 rfl
    (.cons (.of_rd (by decide) fun i hi ↦ by rw [hd1]; exact hTr _ (.inl (inRange_off0 hi)))
      (.cons (.of_rd (by decide) fun i hi ↦ hlr i hi _) .nil))
    (fun _ h ↦ by rw [p7_exit] at h; cases h) hpc1' hm7 fun st2 hm2 hpc2 hdf2 ↦ ?_
  rw [p7_exit] at hpc2
  simp only [PcOk] at hpc2
  obtain ⟨hr152, hr102, hr142, hk2⟩ := p7_regs
  obtain ⟨hv0, hv1, hv2⟩ := p7_vregs
  have hd2 : st2.data.dmem = st.data.dmem := (hm2.dmem_eq hwf7 p7_mem).trans hd1
  have r2 : ∀ r ∈ [Reg64.rax, .rbx, .rdx, .rsi, .rdi, .rsp, .r8, .r9, .r11, .r13],
      reg st2.data r = reg st1.data r := fun r hr ↦ hm2.regs r _ (hk2 r hr)
  have hsw := spill_words (hd1 ▸ hlk)
  have hvecs : Vecs giantW st2.data := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hm2.vregs .mm0 _ hv0 0 (by decide)]
      exact hg1
    · rw [hm2.vregs .mm1 _ hv1 0 (by decide)]; rfl
    · rw [hm2.vregs .mm2 _ hv2 0 (by decide)]
      exact load_of_wordAt (env := env7) (r := 1) (off := 0)
        (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hsw.1)
    · rw [hm2.vregs .mm2 _ hv2 1 (by decide)]
      exact load_of_wordAt (env := env7) (r := 1) (off := 8) hsw.2
  have hcount : (countS.eval env1) = BitVec.ofNat 64 (maxGiant (nb.setWidth 32).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [countS_eval, BitVec.toNat_ofNat, Env.ofMachine_regs,
      show st.data.regs.get64 .rdx = reg st.data .rdx from rfl, hrdx]
    exact (Nat.mod_eq_of_lt (by
      have := countS_eval (env := env1)
      rw [Env.ofMachine_regs, show st.data.regs.get64 .rdx = reg st.data .rdx from rfl, hrdx] at this
      rw [← this]; exact BitVec.isLt _)).symm
  refine cont st2 ⟨by rw [hpc2, hp.label label_4_at, label_4_eq], ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hvecs⟩, hd2, by rw [hdf2, hdf1]; exact hdf⟩ hco hcr ((hm2.regs _ _ hr142).trans rfl)
    ((r2 .rsi (by simp)).trans ((hm1'.regs _ _ (hk1 .rsi (by simp))).trans hrsi))
  · exact (r2 .rsp (by simp)).trans ((hm1'.regs _ _ (hk1 .rsp (by simp))).trans hrsp)
  · rw [r2 .rbx (by simp), r1 _ _ hrbx1]
    simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, l40]
    have : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - 1) + BitVec.ofNat 64 1 := by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]
    rw [this, BitVec.add_sub_cancel]
    rfl
  · exact (r2 .rax (by simp)).trans ((r1 _ _ hrax1).trans l64)
  · exact (r2 .r8 (by simp)).trans (r1 _ _ hr81)
  · rw [r2 .r9 (by simp), r1 _ _ hr91]
    simp only [Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, l40]
    rw [hn, FindProof.ctz_pow e he64]
    show _ = BitVec.ofNat 64 (Nat.log2 n)
    rw [hlog]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show e < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show e < 2 ^ 32 by omega),
      show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (show e < 2 ^ 6 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  · exact (hm2.regs _ _ hr102).trans rfl
  · exact (r2 .r11 (by simp)).trans ((r1 _ _ hr111).trans l56)
  · show st2.data.regs.get64 .r15 = _
    rw [hm2.regs _ _ hr152]
    show env7.load 0 32 8 = h.index.slots
    rw [load_of_wordAt (env := env7) (by rw [Env.ofMachine_mem0, hd1]; exact hsp), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  · exact (r2 .rdi (by simp)).trans ((hm1'.regs _ _ (hk1 .rdi (by simp))).trans hrdi)
  · exact (r2 .rdx (by simp)).trans ((r1 _ _ hrdx1).trans hcount)
  · exact (r2 .r13 (by simp)).trans ((hm1'.regs _ _ (hk1 .r13 (by simp))).trans hr13)

/-! ## The return -/

/-- **`b17`**: the tag word `r10` at `out`, `0` at `out + 8`; the pops and `ret` to the caller,
the callee-saved registers restored. -/
theorem exit17 (hp : Placed code k) (hC : C.Ok) {m0 : MachineData} {R : MachineState → Prop}
    {st : MachineState} {out : BitVec 64} {tag : Nat} (hstk : StackOk m0 48)
    (hfr : ∀ i < 56, C.Mine (stackBelow m0 48 + BitVec.ofNat 64 i)) (hom : ∀ q, InRange out 32 q → C.Mine q)
    (hpc : st.pc = Host.addrOf (k + b17Offset)) (hrsp : reg st.data .rsp = rspOf m0 - 40#64)
    (hrdi : reg st.data .rdi = out) (hr10 : reg st.data .r10 = BitVec.ofNat 64 tag)
    (htag : tag < 2 ^ 64) (hmap : Mapped st.data.dmem (stackBelow m0 48) 56)
    (hpu : DPushed m0 st.data.dmem) (hr13 : reg st.data .r13 = reg m0 .r13)
    (homap : Mapped st.data.dmem out 32) (honw : NoWrap out 32)
    (hoap : Apart (stackBelow m0 48) 56 out 32)
    (cont : ∀ st', st'.pc = retOf m0 → rspOf st'.data = rspOf m0 + 8#64 →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = m0.regs.get64 r) →
      SameOutside st.data.dmem st'.data.dmem (InRange out 16) → Kept st.data.dmem st'.data.dmem →
      WordAt st'.data.dmem out 8 tag → WordAt st'.data.dmem (out + 8#64) 8 0 →
      st'.data.df = st.data.df → Eventually C.tr R st') :
    Eventually C.tr R st := by
  set env := frameEnv m0 st.data 48 [(out, 32)] with henv
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨hmap, frame_noWrap hstk⟩, ⟨homap, honw⟩, trivial⟩
      (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    rw [List.mem_singleton] at he; subst he
    exact hoap
  have hm : Match env retS st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show reg st.data .rsp = stackBelow m0 48 + BitVec.ofInt 64 8
      rw [hrsp, show BitVec.ofInt 64 8 = 8#64 from rfl, stackBelow]
      bv_omega
    · show reg st.data .rdi = out + BitVec.ofInt 64 0
      rw [hrdi, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine run_blk hC (b17_in_code.trans hp.1 (List.cons_ne_nil _ _)) p17.run hwf (.cons (.of_mine hfr) (.cons (.of_mine fun i hi ↦ hom _ (inRange_off0 hi)) .nil))
    (fun _ h ↦ by rw [p17_exit] at h; cases h) hpc hm fun st' hm' hpc' hdf' ↦ ?_
  rw [p17_exit] at hpc'
  simp only [PcOk] at hpc'
  obtain ⟨hrsp', hrbx, hr12, hr14, hr15, hrbp, hr13'⟩ := p17_regs
  have hb1 : env.regions[1]? = some (out, 32) := rfl
  have hpop : ∀ r o, p17.out.reg r = some (.load 0 o 8) →
      WordAt st.data.dmem (stackBelow m0 48 + BitVec.ofNat 64 o) 8 (reg m0 r).toNat →
      st'.data.regs.get64 r = m0.regs.get64 r := fun r o hr hw ↦ by
    rw [hm'.regs _ _ hr]
    show env.load 0 o 8 = _
    rw [load_of_wordAt hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine cont st' ?_ ?_ ?_ ?_ (hm'.kept hwf) ?_ ?_ hdf'
  · rw [hpc']
    exact load_ret (F := 48) (rest := [(out, 32)]) hstk hpu.ret
  · show st'.data.regs.get64 .rsp = _
    rw [hm'.regs _ _ hrsp']
    show stackBelow m0 48 + BitVec.ofInt 64 56 = rspOf m0 + 8#64
    rw [show BitVec.ofInt 64 56 = 56#64 from rfl, stackBelow]
    bv_omega
  · intro r hr
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact hpop _ _ hrbx hpu.rbx
    · exact hpop _ _ hrbp hpu.rbp
    · exact hpop _ _ hr12 hpu.r12
    · exact (hm'.regs _ _ hr13').trans hr13
    · exact hpop _ _ hr14 hpu.r14
    · exact hpop _ _ hr15 hpu.r15
  · intro q hq
    refine hm'.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [p17_mem] at hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    have hwr : w.r = 1 ∧ w.off + w.n ≤ 16 := by
      rcases hw' with rfl | rfl <;> simp
    rw [hwr.1, hb1] at hbs
    cases hbs
    unfold NoWrap at honw
    rw [inRange_num rfl (by omega)]
    omega
  · have := ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf (hm'.bytesAt_write hb1 (o := 0) (n := 8)
      (by decide) (v := .reg .r10) (by rw [p17_mem]; decide))
    rw [show out + BitVec.ofNat 64 0 = out by rw [show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero]] at this
    have e : (Sym.reg .r10).eval env = BitVec.ofNat 64 tag := hr10
    rwa [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htag] at this
  · have := ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf (hm'.bytesAt_write hb1 (o := 8) (n := 8)
      (by decide) (v := .lit 0) (by rw [p17_mem]; decide))
    exact this

end

end ProverX64V3Clmul.Hints.DlogProof
