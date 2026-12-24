module

public import ProverX64V3Clmul.Hints.LogMiss.Grow

/-!
# `GPow::log_miss`: `pow(k)` and the home slot (`b4`)

From `b4` with the table `t` covering `k`: `g^k` in RSI (`pow4`), its home slot in `index` in RDI,
the mask `n - 1` in RCX, the slot count in R8, the mix in R9; on to `b5`. `idxOf` is `index` as the
probe reads it (`FindProof.Co`).
-/

namespace ProverX64V3Clmul.Hints.LogMissProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr LeanVM.Parameters ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.GPowLogMiss ProverX64V3Clmul.Calib ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.LibcWitness (load_of_wordAt)

@[expose] public section

/-- `index` of `t` in the blocks `h`, as the probe reads it. -/
def idxOf (h : GPowHdr) (t : GPow) : FindProof.Co :=
  ⟨t.index, Nat.log2 t.index.slots.size, h.index.slots, h.index.tags⟩

end

public section

/-- Subranges of ranges apart are apart. -/
theorem apart_sub {a b : BitVec 64} {n m o o' n' m' : Nat} (h : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (h1 : o + n' ≤ n) (h2 : o' + m' ≤ m) (hn' : 0 < n') (hm' : 0 < m') :
    Apart (a + BitVec.ofNat 64 o) n' (b + BitVec.ofNat 64 o') m' := by
  unfold NoWrap at ha hb
  unfold Apart at h ⊢
  rw [toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)]
  omega

theorem add_zero' (a : BitVec 64) : a + BitVec.ofNat 64 0 = a := by
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

variable [Host] {k : Nat} {c : Call}

/-- **`index` in memory**, from the table at a state of the run. -/
theorem idx_at {σ : RtState} {h : GPowHdr} {t : GPow} {tb : Option GPowHdr}
    {d : MachineData} (cr : Carry c σ h t tb d) : (idxOf h t).At d.dmem := by
  have hsl : NoWrap h.index.slots (16 * t.index.slots.size) :=
    cr.disj.1 (h.index.slots, 16 * t.index.slots.size) (by simp [GPowHdr.blocks, IndexHdr.blocks])
  have htg : NoWrap h.index.tags t.index.slots.size :=
    cr.disj.1 (h.index.tags, t.index.slots.size) (by simp [GPowHdr.blocks, IndexHdr.blocks])
  exact FindProof.Co.At.of_indexAt cr.gp.2.2.2.1 cr.inv.index_wf hsl htg

/-- **`b4`**: `pow(k)`, `g^k` (`y`) in RSI, its home slot in RDI, the mask in RCX, the slot count
in R8, the mix in R9; on to `b5`. -/
theorem pow4 (hp : Placed code k) (hdk : DfKept) (C : Ctx c) {σ : RtState} {h : GPowHdr}
    {t : GPow} {tb : Option GPowHdr} {R : MachineState → Prop} {kk : Nat}
    (hcov : kk / 64 < t.strides.size) {st : MachineState} (hst : At k c σ h t tb b4Offset st)
    (hr14 : reg st.data .r14 = BitVec.ofNat 64 (kk / 64)) (hr15 : reg st.data .r15 = BitVec.ofNat 64 kk)
    (cont : ∀ st' y, At k c σ h t tb b5Offset st' → FindProof.kOf y = t.pow kk → reg st'.data .rsi = y →
      reg st'.data .rdi = BitVec.ofNat 64 (FindProof.homeOf (idxOf h t) y) →
      reg st'.data .rcx = BitVec.ofNat 64 ((idxOf h t).n - 1) →
      reg st'.data .r8 = BitVec.ofNat 64 (idxOf h t).n → reg st'.data .r9 = FindProof.mixB y →
      reg st'.data .rdx = reg st.data .rdx → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have cr := hst.cr
  have hg := cr.gp
  have hinv := cr.inv
  have hco := idx_at cr
  have hn := hco.pow
  have he := hco.e_lt
  have hnle := hco.n_le
  have h648 : gpowBytes = 648 := rfl
  have hanw := C.a_noWrap
  -- The regions: the header, the stride, the first power, the lookup.
  set j := kk / 64 with hj
  set i := kk % 64 with hi
  have hi64 : i < 64 := Nat.mod_lt _ (by decide)
  have hcap : t.strides.size ≤ h.cap.toNat := hg.1.2.2.2
  have hsb : (h.strides, 8 * h.cap.toNat) ∈ h.blocks t := by simp [GPowHdr.blocks]
  have hsnw : NoWrap h.strides (8 * h.cap.toNat) := cr.disj.1 _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ hsb))
  have hga : Apart c.a gpowBytes h.strides (8 * h.cap.toNat) :=
    List.rel_of_pairwise_cons (List.Pairwise.of_cons cr.disj.2) hsb
  have hlm : lookupL ∈ lookupLabels := by simp [lookupLabels, lookupL]
  obtain ⟨hlk0, hal, -⟩ := (C.consts).1 lookupL hlm
  have hlkC : ∀ i < 16, ConstByte (addrOf lookupL + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inl ⟨lookupL, hlm, inRange_off0 hi⟩
  have hlk : BytesAt st.data.dmem (addrOf lookupL) Field.Inv.spillBytes := fun i hi' ↦ by
    have hi16 : i < 16 := by simpa [Field.Inv.spillBytes] using hi'
    obtain ⟨hgg, -, hm, hs⟩ := cr.cst C (hlkC i hi16)
    rw [cr.get_eq (HintsConsts.solid C.consts C.stk_noWrap (hlkC i hi16)).1 hs hgg hm]
    exact hlk0 i hi'
  have hLnw : NoWrap (addrOf lookupL) 16 := ((C.consts).1 lookupL hlm).2.2.1
  have hLa : Apart (addrOf lookupL) 16 c.a gpowBytes := ((C.coff0 _ List.mem_cons_self).1 lookupL hlm)
  have hLs : Apart (addrOf lookupL) 16 h.strides (8 * h.cap.toNat) := (cr.coff _ hsb).1 lookupL hlm
  set env := Env.ofMachine st.data [(c.a, 136), (h.strides + BitVec.ofNat 64 (8 * j), 8),
    (c.a + BitVec.ofNat 64 (136 + 8 * i), 8), (addrOf lookupL, 16)] with henv
  have hsw : WordAt st.data.dmem (h.strides + BitVec.ofNat 64 (8 * j)) 8 t.strides[j].lane.toNat :=
    hg.2.2.1 j hcov
  have hfi : i < t.first.size := by rw [hg.2.2.2.2.2.1]; exact hi64
  have hfw : WordAt st.data.dmem (c.a + BitVec.ofNat 64 (136 + 8 * i)) 8
      (t.first[i]'hfi).lane.toNat :=
    hg.2.2.2.2.2.2 i hfi
  have hwf : env.WF := by
    unfold NoWrap at hanw hsnw hLnw
    refine Env.wf_of ⟨⟨fun i hi ↦ cr.fr.1 _ (C.heap.2.1 i (by omega)),
        by show c.a.toNat + 136 ≤ 2 ^ 64; omega⟩,
      ⟨hsw.1, by
        show (h.strides + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ 2 ^ 64
        rw [toNat_add_of_lt (by omega)]; omega⟩,
      ⟨hfw.1, by
        show (c.a + BitVec.ofNat 64 (136 + 8 * i)).toNat + 8 ≤ 2 ^ 64
        rw [toNat_add_of_lt (by omega)]; omega⟩,
      ⟨fun i hi ↦ by
        show (st.data.dmem.get? (addrOf lookupL + BitVec.ofNat 64 i)).isSome
        rw [hlk i (by simp [Field.Inv.spillBytes]; omega)]; rfl, hLnw⟩, trivial⟩
      (.cons ?_ (.cons ?_ (.cons ?_ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))))
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · have := apart_sub (o := 0) (o' := 8 * j) (n' := 136) (m' := 8) hga hanw hsnw (by omega)
          (by have := Nat.mul_le_mul_left 8 (show j + 1 ≤ h.cap.toNat by omega); omega) (by decide) (by decide)
        rwa [add_zero'] at this
      · show c.a.toNat + 136 ≤ (c.a + BitVec.ofNat 64 (136 + 8 * i)).toNat ∨
          (c.a + BitVec.ofNat 64 (136 + 8 * i)).toNat + 8 ≤ c.a.toNat
        rw [toNat_add_of_lt (by omega)]; omega
      · have := apart_sub (o := 0) (o' := 0) (n' := 16) (m' := 136) hLa hLnw hanw (by omega)
          (by omega) (by decide) (by decide)
        rw [add_zero', add_zero'] at this
        exact this.symm
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · have := apart_sub (o := 8 * j) (o' := 136 + 8 * i) (n' := 8) (m' := 8) hga.symm hsnw hanw
          (by have := Nat.mul_le_mul_left 8 (show j + 1 ≤ h.cap.toNat by omega); omega) (by omega)
          (by decide) (by decide)
        exact this
      · have := apart_sub (o := 8 * j) (o' := 0) (n' := 8) (m' := 16) hLs.symm hsnw hLnw
          (by have := Nat.mul_le_mul_left 8 (show j + 1 ≤ h.cap.toNat by omega); omega) (by omega)
          (by decide) (by decide)
        rwa [add_zero'] at this
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      have := apart_sub (o := 136 + 8 * i) (o' := 0) (n' := 8) (m' := 16) hLa.symm hanw hLnw
        (by omega) (by omega) (by decide) (by decide)
      rwa [add_zero'] at this
  -- The loads.
  have hd := cr.gp.1.2.1
  have l08 : env.load 0 8 8 = h.strides := by
    rw [load_of_wordAt (env := env) (r := 0) (off := 8) hd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hix := hg.2.2.2.1
  have l40 : env.load 0 40 8 = BitVec.ofNat 64 (2 ^ (idxOf h t).e) := by
    have hw := hix.1.2.2.1
    rw [FindProof.add_ofNat_add'] at hw
    rw [load_of_wordAt (env := env) (r := 0) (off := 40) hw]
    exact congrArg _ hn
  have l64 : env.load 0 64 8 = BitVec.ofNat 64 (idxOf h t).n := by
    have hw := hix.2.1.2.2.1
    rw [FindProof.add_ofNat_add', FindProof.add_ofNat_add'] at hw
    exact load_of_wordAt (env := env) (r := 0) (off := 64) hw
  have l1 : env.load 1 0 8 = (t.strides[j]'hcov).lane.toBitVec := by
    rw [load_of_wordAt (env := env) (r := 1) (off := 0) (by rw [show env.base 1 = _ from rfl, add_zero']; exact hsw),
      ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l2 : env.load 2 0 8 = (t.first[i]'hfi).lane.toBitVec := by
    rw [load_of_wordAt (env := env) (r := 2) (off := 0) (by rw [show env.base 2 = _ from rfl, add_zero']; exact hfw),
      ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hspw := DlogProof.spill_words hlk
  have l30 : env.load 3 0 8 = BitVec.ofNat 64 Field.Inv.spillLo :=
    load_of_wordAt (env := env) (r := 3) (off := 0) (by rw [show env.base 3 = _ from rfl, add_zero']; exact hspw.1)
  have l38 : env.load 3 8 8 = BitVec.ofNat 64 Field.Inv.spillHi :=
    load_of_wordAt (env := env) (r := 3) (off := 8) hspw.2
  set y := ProverAsm.FieldE.mul64 (t.strides[j]'hcov).lane.toBitVec (t.first[i]'hfi).lane.toBitVec
    with hy
  have hpv : powV.eval env = y := by rw [powV_eval (vecOk_loads l30 l38), l1, l2]
  have hky : FindProof.kOf y = t.pow kk := by
    show ProverAsm.FieldE.kOf y = _
    rw [hy, ProverAsm.FieldE.kOf_mul64, ProverAsm.FieldE.kOf_lane, ProverAsm.FieldE.kOf_lane,
      GPow.pow, stride_eq, getElem!_pos t.strides j hcov, getElem!_pos t.first i hfi]
  -- The match.
  have hm : Match env powS st.data := by
    refine match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ trivial ⟨rfl, trivial⟩ ⟨?_, trivial⟩
      ⟨?_, ?_, ?_, trivial⟩
    · show ((BinOp.apply .and .W64 (addrOf lookupL + BitVec.ofInt 64 0) (BitVec.ofNat 64 15))).toNat < 1
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      simp
      omega
    · show reg st.data .rbx = c.a + BitVec.ofInt 64 0
      rw [hst.rbx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show BinOp.apply .add .W64 (env.load 0 8 8) (BinOp.apply .mul .W64 (reg st.data .r14)
        (BitVec.ofNat 64 8)) = h.strides + BitVec.ofNat 64 (8 * j) + BitVec.ofInt 64 0
      rw [l08, hr14, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, Nat.mul_comm]
    · show BinOp.apply .add .W64 (reg st.data .rbx) (BinOp.apply .mul .W64
        (BinOp.apply .and .W32 (reg st.data .r15) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 8)) =
          c.a + BitVec.ofNat 64 (136 + 8 * i) + BitVec.ofInt 64 (-136)
      rw [hst.rbx, hr15]
      have e1 : BinOp.apply .mul .W64 (BinOp.apply .and .W32 (BitVec.ofNat 64 kk)
          (BitVec.ofNat 64 63)) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * i) := by
        have hand : BinOp.apply .and .W32 (BitVec.ofNat 64 kk) (BitVec.ofNat 64 63) =
            BitVec.ofNat 64 i := by
          apply BitVec.eq_of_toNat_eq
          simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and,
            BitVec.toNat_ofNat]
          rw [show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
            Nat.mod_mod_of_dvd kk (show 2 ^ 32 ∣ 2 ^ 64 from Nat.pow_dvd_pow 2 (by decide)),
            Nat.mod_mod_of_dvd kk (show 2 ^ 6 ∣ 2 ^ 32 from Nat.pow_dvd_pow 2 (by decide))]
          rfl
        rw [hand]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [← BitVec.ofNat_mul, Nat.mul_comm]
      rw [e1, BitVec.ofNat_add, show BitVec.ofInt 64 (-136) = -BitVec.ofNat 64 136 from rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      abel
  refine FindProof.run_block hdk (b4_in_code.trans hp.1 (List.cons_ne_nil _ _)) p4.run hwf
    (fun _ h ↦ by rw [p4_exit] at h; cases h) hst.pc hm fun st1 hm1 hpc1 hdf1 ↦ ?_
  obtain ⟨hrsi1, hrdi1, hrcx1, hr81, hr91, hrax1, hk1⟩ := p4_regs
  have hhome := hco.home_lt y
  have hidx : idxL.eval env = BitVec.ofNat 64 (FindProof.homeOf (idxOf h t) y) := by
    apply BitVec.eq_of_toNat_eq
    rw [idxL_eval he l40, hpv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hco.home_eq]
  have hc : (SBool.not (.cmp .ult .W64 idxL (.load 0 64 8))).eval env = false := by
    show (!(CmpOp.apply .ult .W64 (idxL.eval env) (env.load 0 64 8))) = false
    rw [hidx, l64]
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show FindProof.homeOf (idxOf h t) y < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show (idxOf h t).n < 2 ^ 64 by omega), hhome, decide_true, Bool.not_true]
  rw [p4_exit] at hpc1
  simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte] at hpc1
  have hk1' : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13], reg st1.data r = reg st.data r := fun r hr ↦
    hm1.regs _ _ (hk1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto))
  refine cont st1 y (At.keep C hst (by rw [hpc1, Nat.add_assoc, b4_next]) hk1' hdf1
      (hm1.dmem_eq hwf p4_mem)) hky ((hm1.regs _ _ hrsi1).trans hpv)
    ((hm1.regs _ _ hrdi1).trans hidx) ?_ ((hm1.regs _ _ hr81).trans (by show env.load 0 40 8 = _; rw [l40, ← hn]))
    ((hm1.regs _ _ hr91).trans (by rw [mixL_eval, hpv])) (hm1.regs _ _ (hk1 .rdx (by simp)))
  rw [show reg st1.data .rcx = st1.data.regs.get64 .rcx from rfl, hm1.regs _ _ hrcx1,
    maskL_eval l40, hn]

end

end ProverX64V3Clmul.Hints.LogMissProof
