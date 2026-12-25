module

public import ProverX64V3Clmul.Shim.ProgramNew.KeccakHash.Tail
import ProverAsm.Heavy

/-!
# `keccak_hash`: the whole blocks

`entry_step`: the prologue zeroes the state and splits the length by `136` with a multiply-high
(`blocks_eval`); with a whole block it enters the loop, else it goes on to `memcpy`'s call. `loop_step`
absorbs block `i`, `back_step` goes back to the loop's head or, after the last block, copies the state's
lanes for the last block's XOR and calls `memcpy`. `blocks_run` chains them: from the entry to
`memcpy`'s call (`Cp`), the state all whole blocks absorbed.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Hasher ProverAsm.Runtime
open LeanVM.Semantics LeanVM.Protocol.KeccakHash ProverAsm.Model.Keccak.Sponge
open ProverAsm.Bus.X64.LayoutTables (rsp_sub VerifierKeccakFSpec)
open ProverX64V3Clmul.Isa.HashKeccakHash (code jumpTargets)

@[expose] public section

/-- **At the loop's cuts**, block `i` at R12, `s` blocks absorbed. -/
structure Lp (S : Nat) (m0 : MachineData) (bs : List UInt8) (i s : Nat) (d : MachineData) : Prop where
  fr : Fr S m0 8 d
  r12 : reg d .r12 = reg m0 .rsi + BitVec.ofNat 64 (136 * i)
  r13 : reg d .r13 = frAt m0 + BitVec.ofNat 64 8
  r14 : reg d .r14 = BitVec.ofNat 64 (bs.length % 136)
  r15 : reg d .r15 = reg m0 .rsi + BitVec.ofNat 64 (136 * (bs.length / 136))
  st : St m0 d (stN bs s)

/-- **At `memcpy`'s call**: the whole blocks absorbed, the last block zero, the arguments. -/
structure Cp [Host] (k S : Nat) (m0 : MachineData) (bs : List UInt8) (st : MachineState) : Prop where
  pc : st.pc = Kraken.Labels.label! "memcpy"
  ret : retOf st.data = Host.addrOf (k + 80)
  md : Md S m0 0 (stN bs (bs.length / 136)) (bs.length % 136) (fun _ ↦ 0) st.data
  rdi : reg st.data .rdi = frAt m0 + BitVec.ofNat 64 216
  rsi : reg st.data .rsi = reg m0 .rsi + BitVec.ofNat 64 (136 * (bs.length / 136))
  rdx : reg st.data .rdx = BitVec.ofNat 64 (bs.length % 136)

/-- The multiply-high of the length. -/
def mulS : Sym := .bin .mulhi .W64 (.reg .rdx) (.lit 17361641481138401521)

/-- The whole blocks' bytes, as the prologue computes them. -/
def blocksS : Sym :=
  .bin .add .W64 (.bin .and .W64 mulS (.lit 18446744073709551488))
    (.bin .mul .W64 (.bin .shr .W64 mulS (.lit 7)) (.lit 8))

/-- There is a whole block, as the prologue tests it. -/
def blocksC : SBool := .not (.cmp .eq .W64 (.bin .and .W64 blocksS blocksS) (.lit 0))

end

public section

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun he ↦ h (by
  have := congrArg BitVec.toNat he
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)

section
variable [Kraken.Labels] {env : Env}

theorem mul_eval : (mulS.eval env).toNat =
    (env.regs .rdx).toNat * 17361641481138401521 / 2 ^ 64 := by
  have hx := (env.regs .rdx).isLt
  simp only [mulS, Sym.eval, BinOp.apply, low_W64, ext_W64, Width.bits, BitVec.unsigned]
  rw [show ((env.regs .rdx).toNat : Int) * ((BitVec.ofNat 64 17361641481138401521).toNat : Int) =
    (((env.regs .rdx).toNat * 17361641481138401521 : Nat) : Int) by simp,
    ← Int.natCast_shiftRight, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)]
    exact Nat.mul_lt_mul_of_lt_of_le hx (by decide) (by decide))

/-- **The whole blocks' bytes**: `136 (len / 136)`. -/
theorem blocks_eval : blocksS.eval env =
    BitVec.ofNat 64 (136 * ((env.regs .rdx).toNat / 136)) := by
  have hx := (env.regs .rdx).isLt
  have hm := mul_eval (env := env)
  have e : blocksS.eval env = (mulS.eval env &&& BitVec.ofNat 64 18446744073709551488) +
      (mulS.eval env >>> 7) * BitVec.ofNat 64 8 := by
    simp only [blocksS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  have hq := mulhi136 hx
  rw [← hm] at hq
  have hL : (BitVec.ofNat 64 18446744073709551488).toNat = 2 ^ 64 - 2 ^ 7 := by decide
  rw [e]
  generalize mulS.eval env = h at hq
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_and, hL, and_neg128 h.isLt, BitVec.toNat_mul,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem blocksC_eval : blocksC.eval env = decide (0 < (env.regs .rdx).toNat / 136) := by
  have hx := (env.regs .rdx).isLt
  have e : blocksC.eval env = !(blocksS.eval env == BitVec.ofNat 64 0) := by
    simp only [blocksC, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self]
  rw [e, blocks_eval]
  by_cases h : 0 < (env.regs .rdx).toNat / 136
  · rw [beq_eq_false_iff_ne.mpr (ofNat_ne (by omega) (by decide) (by omega)), decide_eq_true h]
    rfl
  · rw [show (env.regs .rdx).toNat / 136 = 0 by omega]
    rfl

end

variable [Host] {k S : Nat} {rt : Runtime} {σ : RtState} {bs : List UInt8} {m0 : MachineData}

omit [Host] in
/-- The frame's bytes a walk zeroed. -/
theorem fb_zero [Kraken.Labels] {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d')
    (h0 : env.regions[0]? = some (frAt m0, 536)) {o t : Nat} (ho : o < 536)
    (hw : findWrite 0 o S'.mem = some (.lit 0, t)) : fb m0 d' o = 0 := by
  rw [walk_fb hm h0 ho, hw]
  show byteOf (BitVec.ofNat 64 0) t = 0
  simp [byteOf]

/-! ## The entry -/

/-- **The entry**: to the loop's head with a whole block, else to `memcpy`'s call. -/
theorem entry_step (hp : Placed code k) (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length)
    {R : MachineState → Prop}
    (cont : ∀ d, 0 < bs.length / 136 → Lp S m0 bs 0 0 d →
      Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + 38)⟩)
    (contE : ∀ st, Cp k S m0 bs st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hS := g.hS; have hs := g.s; have hs8 := g.s8
  have hF := frAt_toNat g
  have hrdx : (reg m0 .rdx).toNat = bs.length := hpre.2.2.1
  obtain ⟨hgN, hgS⟩ := got_side hpre g
  have hgot : ∀ i < 8, m0.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) =
      some (byteOf (Kraken.Labels.label! "memcpy").toBitVec i) := fun i hi ↦
    ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hpre.1.2.2.2.2.1 (by decide) hi
  have hgm : Mapped m0.dmem (gotAddr "memcpy") 8 := fun i hi ↦ by rw [hgot i hi]; rfl
  let env := Env.ofMachine m0 [(frAt m0, 536), (gotAddr "memcpy", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 80)).toBitVec
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨fun i hi ↦ stack_mapped hpre
      (by rw [frAt_add g hi]; omega) (by rw [frAt_add g hi]; omega), by
      show (frAt m0).toNat + 536 ≤ 2 ^ 64
      rw [hF]; omega⟩, ⟨hgm, hgN⟩, trivial⟩
    (List.pairwise_pair.mpr (by
      show (frAt m0).toNat + 536 ≤ (gotAddr "memcpy").toNat ∨
        (gotAddr "memcpy").toNat + 8 ≤ (frAt m0).toNat
      rw [hF]; omega))).toWFRo
  have hm : Match env entryS m0 :=
    (match_ofMachine (m := m0) (regions := [(frAt m0, 536), (gotAddr "memcpy", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 80)).toBitVec) (sregions := [536, 8])
      (known := [(.rsp, .ptr 0 528)]) (labels := []) (bounds := [])
      (aliases := [(.label "memcpy@GOTPCREL", 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨(BitVec.sub_add_cancel _ _).symm, trivial⟩ trivial trivial
      ⟨(BitVec.add_zero _).symm, trivial⟩).withKnownBytes fun i hi ↦ by
        rw [Nat.zero_add]
        exact hgot i hi
  have h0 : env.regions[0]? = some (frAt m0, 536) := rfl
  have hq : blocksS.eval env = BitVec.ofNat 64 (136 * (bs.length / 136)) := by
    rw [blocks_eval, show env.regs .rdx = reg m0 .rdx from rfl, hrdx]
  have hc : blocksC.eval env = decide (0 < bs.length / 136) := by
    rw [blocksC_eval, show env.regs .rdx = reg m0 .rdx from rfl, hrdx]
  have h14 : (Sym.bin .sub .W64 (.reg .rdx) blocksS).eval env = BitVec.ofNat 64 (bs.length % 136) := by
    have e : (Sym.bin .sub .W64 (.reg .rdx) blocksS).eval env = reg m0 .rdx - blocksS.eval env := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rfl
    have := (reg m0 .rdx).isLt
    rw [e, hq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hrdx]
    omega
  have h15 : (Sym.bin .add .W64 (.reg .rsi) blocksS).eval env =
      reg m0 .rsi + BitVec.ofNat 64 (136 * (bs.length / 136)) := by
    rw [← hq]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  -- What both ends keep.
  have hfr : ∀ {S' : SState} {d : MachineData} {o : Nat}, Match env S' d →
      (∀ w ∈ S'.mem, w.r = 0 ∧ w.off + w.n ≤ 528) →
      (∀ p ∈ slots, ∀ i < 8, findWrite 0 (p.1 + i) S'.mem = some (.reg p.2, i)) →
      reg d .rsp = frAt m0 + BitVec.ofNat 64 o → S'.reg .rbx = some (.reg .rdi) →
      S'.reg .rbp = some (.reg .rbp) → Fr S m0 o d := fun {S' d o} hm1 hlow hsl hrsp hbx hbp ↦
    { rsp := hrsp
      rbx := hm1.regs .rbx _ hbx
      rbp := hm1.regs .rbp _ hbp
      slots := fun p hpm i hi ↦ by
        have hb := slots_bound p hpm
        rw [hm1.mem 0 _ 536 h0 (p.1 + i) (by omega)]
        unfold memByte
        rw [hsl p hpm i hi]
        rfl
      same := fun p hpn ↦ hm1.get?_mem0_ro hwf fun ⟨w, hw', b, sz, hb, h1, h2⟩ ↦ hpn (by
        obtain ⟨hr, hle⟩ := hlow w hw'
        rw [hr, h0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [hF] at h1 h2
        omega)
      kept := hm1.kept_ro hwf
      df := hm1.df.trans hpre.2.1 }
  have hz : ∀ {d : MachineData}, (∀ j < 200, fb m0 d (8 + j) = 0) → St m0 d (stN bs 0) :=
    fun h j hj ↦ (h j hj).trans (getD_lanesBytes_zero j).symm
  refine walk_then hp wEntry hwf ⟨trivial, rfl, trivial⟩ rfl hm
    ⟨fun st ⟨hm1, hcs, hpc⟩ ↦ ?_, fun st ⟨hm1, hcs, hpc⟩ ↦ ?_, trivial⟩
  · have hpos : 0 < bs.length / 136 := of_decide_eq_true (hc.symm.trans hcs.1)
    obtain ⟨d, pc⟩ := st
    obtain rfl : pc = Host.addrOf (k + 38) := hpc
    have hm1 : Match env wEntry.S0 d := hm1
    refine cont d hpos ⟨hfr hm1 entry_low.1 (fun p hpm i hi ↦ (entry_slots p hpm i hi).1)
      ((hm1.regs .rsp (.ptr 0 8) rfl).trans (eval_ptr h0 8)) rfl rfl, ?_,
      (hm1.regs .r13 (.ptr 0 8) rfl).trans (eval_ptr h0 8), (hm1.regs .r14 _ rfl).trans h14,
      (hm1.regs .r15 _ rfl).trans h15,
      hz fun j hj ↦ fb_zero hm1 h0 (by omega) (entry_zero.1 j hj)⟩
    exact (hm1.regs .r12 (.reg .rsi) rfl).trans (BitVec.add_zero _).symm
  · have hn : bs.length / 136 = 0 := Nat.eq_zero_of_not_pos (of_decide_eq_false (hc.symm.trans hcs.1))
    have hm1 : Match env wEntry.S1 st.data := hm1
    have hzs : ∀ j < 200, fb m0 st.data (8 + j) = 0 := fun j hj ↦
      fb_zero hm1 h0 (by omega) (entry_zero.2 j hj)
    have hzt : ∀ j < 264, ¬(136 ≤ j ∧ j < 144) → fb m0 st.data (216 + j) = 0 := fun j hj hn ↦
      fb_zero hm1 h0 (by omega) ((entry_tail j hj).trans (ite_neg' hn _ _))
    refine contE st ⟨hpc.1, hpc.2, ⟨hfr hm1 entry_low.2 (fun p hpm i hi ↦ (entry_slots p hpm i hi).2)
      ((hm1.regs .rsp (.ptr 0 0) rfl).trans (eval_ptr h0 0)) rfl rfl, fun i hi ↦ ?_,
      (hm1.regs .r14 _ rfl).trans h14, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_,
      by rw [hn]; exact hz hzs, fun j hj ↦ hzt j (by omega) (by omega)⟩,
      (hm1.regs .rdi (.ptr 0 216) rfl).trans (eval_ptr h0 216), (hm1.regs .rsi _ rfl).trans h15,
      (hm1.regs .rdx _ rfl).trans h14⟩
    · rw [show reg st.data .r12 = BitVec.ofNat 64 0 from hm1.regs .r12 (.lit 0) rfl,
        show 120 + i = 8 + (112 + i) by omega, hzs _ (by omega)]
      simp [byteOf]
    · rw [show 392 + j = 216 + (176 + j) by omega, hzt _ (by omega) (by omega), hzs _ (by omega)]
    · rw [show 360 + j = 216 + (144 + j) by omega, hzt _ (by omega) (by omega),
        show 40 + j = 8 + (32 + j) by omega, hzs _ (by omega)]
    · rw [show 424 + j = 216 + (208 + j) by omega, hzt _ (by omega) (by omega),
        show 72 + j = 8 + (64 + j) by omega, hzs _ (by omega)]
    · rw [show 456 + j = 216 + (240 + j) by omega, hzt _ (by omega) (by omega),
        show 104 + j = 8 + (96 + j) by omega, hzs _ (by omega)]

/-! ## The loop -/

/-- **A block absorbed**: block `i` XORed into the rate, then `keccak_f`. -/
theorem loop_step (hp : Placed code k) (hkf : VerifierKeccakFSpec)
    (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) {i : Nat} (hi : i < bs.length / 136)
    {d : MachineData} (h : Lp S m0 bs i i d) {R : MachineState → Prop}
    (cont : ∀ d', Lp S m0 bs i (i + 1) d' →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + 56)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + 38)⟩ := by
  have hle : 136 * i + 136 ≤ bs.length := by omega
  have hbN : (reg m0 .rsi + BitVec.ofNat 64 (136 * i)).toNat = (reg m0 .rsi).toNat + 136 * i :=
    src_add g (by omega)
  have hgd := g.d
  have hgs := g.ds (by omega)
  have hsrc : ∀ j < 136, d.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 (136 * i) + BitVec.ofNat 64 j) =
      some (bs.getD (136 * i + j) 0) := fun j hj ↦ by
    rw [Hasher.add_ofNat_add]
    exact h.fr.src hpre g (by omega)
  let env := Env.ofMachine d [(frAt m0, 536), (reg m0 .rsi + BitVec.ofNat 64 (136 * i), 136)]
    (fun _ ↦ 0) (Host.addrOf (k + 56)).toBitVec
  have hwf : env.WFRo := h.fr.wf2 hpre g (fun j hj ↦ by rw [hsrc j hj]; rfl) (by rw [hbN]; omega)
    (by rw [hbN]; omega)
  have h0 : env.regions[0]? = some (frAt m0, 536) := rfl
  have hm : Match env loopS d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.fr.rsp, h.r12.trans (BitVec.add_zero _).symm, trivial⟩
      trivial trivial trivial
  refine walk_then hp wLoop hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st ⟨hm1, _, hpc⟩ ↦ ?_, trivial⟩
  have hfr1 : Fr S m0 0 st.data := h.fr.step g
    ((hm1.regs .rsp (.ptr 0 0) rfl).trans (eval_ptr h0 0)) (hm1.regs .rbx (.reg .rbx) rfl)
    (hm1.regs .rbp (.reg .rbp) rfl) (walk_low g hm1 hwf h0 loop_low) (hm1.kept_ro hwf) hm1.df
  have hrdi : reg st.data .rdi = frAt m0 + BitVec.ofNat 64 8 :=
    (hm1.regs .rdi (.reg .r13) rfl).trans h.r13
  have hA : ProverAsm.Statement.Keccak.lanesOf
      (NativeRustcX64.bytesOf st.data.dmem (frAt m0 + BitVec.ofNat 64 8) 200) =
        xorRate (stN bs i) (blockOf bs (136 * i)) := lanesOf_absorb fun j hj ↦ by
    rw [getD_bytesOf _ _ hj, Hasher.add_ofNat_add]
    show fb m0 st.data (8 + j) = _
    rw [walk_fb hm1 h0 (by omega), loop_state j hj]
    by_cases h136 : j < 136
    · rw [ite_pos' h136, ite_pos' h136]
      simp only [Option.map_some, Option.getD_some, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [byteOf_xor, byteOf_frame (by omega), show 8 + 8 * (j / 8) + j % 8 = 8 + j by omega,
        h.st j hj, byteOf_load (by omega) (by omega), show 8 * (j / 8) + j % 8 = j by omega]
      show _ ^^^ (d.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 (136 * i) + BitVec.ofNat 64 j)).getD 0 = _
      rw [hsrc j h136, Option.getD_some]
    · rw [ite_neg' h136, ite_neg' h136]
      exact h.st j hj
  refine call_leaf hpc hkf (kf_pre hpre g hfr1 hrdi) fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hfr2, hst2, hsv⟩ := kf_post g hfr1 hrdi hA hrsp2 hpost
  obtain ⟨d2, pc2⟩ := st2
  obtain rfl : pc2 = Host.addrOf (k + 56) := hpc2
  exact cont d2 ⟨hfr2,
    (hsv .r12 rfl).trans ((hm1.regs .r12 (.ptr 1 0) rfl).trans (BitVec.add_zero _)),
    (hsv .r13 rfl).trans ((hm1.regs .r13 (.reg .r13) rfl).trans h.r13),
    (hsv .r14 rfl).trans ((hm1.regs .r14 (.reg .r14) rfl).trans h.r14),
    (hsv .r15 rfl).trans ((hm1.regs .r15 (.reg .r15) rfl).trans h.r15),
    by rw [stN_succ]; exact hst2⟩

/-- **After a block**: to the next one, or, after the last, to `memcpy`'s call. -/
theorem back_step (hp : Placed code k) (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length)
    {i : Nat} (hi : i < bs.length / 136) {d : MachineData} (h : Lp S m0 bs i (i + 1) d)
    {R : MachineState → Prop}
    (cont : ∀ d', i + 1 < bs.length / 136 → Lp S m0 bs (i + 1) (i + 1) d' →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + 38)⟩)
    (contE : ∀ st, Cp k S m0 bs st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + 56)⟩ := by
  obtain ⟨hgN, hgS⟩ := got_side hpre g
  have hgd := g.d
  let env := Env.ofMachine d [(frAt m0, 536), (gotAddr "memcpy", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 80)).toBitVec
  have hwf : env.WFRo := h.fr.wf2 hpre g (fun j hj ↦ by rw [h.fr.got hpre g hj]; rfl) hgN hgS
  have h0 : env.regions[0]? = some (frAt m0, 536) := rfl
  have hm : Match env backS d :=
    (match_ofMachine (m := d) (regions := [(frAt m0, 536), (gotAddr "memcpy", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 80)).toBitVec) (sregions := [536, 8])
      (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.label "memcpy@GOTPCREL", 1, 0)]) ⟨rfl, rfl, trivial⟩ ⟨h.fr.rsp, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩).withKnownBytes fun i hi ↦ by
        rw [Nat.zero_add]
        exact h.fr.got hpre g hi
  have hnext : reg d .r12 + BitVec.ofNat 64 136 = reg m0 .rsi + BitVec.ofNat 64 (136 * (i + 1)) := by
    rw [h.r12, Hasher.add_ofNat_add, Nat.mul_succ]
  have h12 : (Sym.bin .add .W64 (.lit 136) (.reg .r12)).eval env =
      reg m0 .rsi + BitVec.ofNat 64 (136 * (i + 1)) := by
    rw [← hnext, BitVec.add_comm]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  have hc : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 136) (.reg .r12)) (.reg .r15))).eval env =
      !decide (i + 1 = bs.length / 136) := by
    have e : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 136) (.reg .r12)) (.reg .r15))).eval env =
        !((Sym.bin .add .W64 (.lit 136) (.reg .r12)).eval env == reg d .r15) := by
      simp only [SBool.eval, CmpOp.apply, low_W64]
      rfl
    rw [e, h12, h.r15]
    by_cases hl : i + 1 = bs.length / 136
    · rw [hl, decide_eq_true rfl, beq_self_eq_true]
    · have hne : reg m0 .rsi + BitVec.ofNat 64 (136 * (i + 1)) ≠
          reg m0 .rsi + BitVec.ofNat 64 (136 * (bs.length / 136)) := fun he ↦
        ofNat_ne (by omega) (by omega) (by omega) ((BitVec.add_right_inj _).mp he)
      rw [beq_eq_false_iff_ne.mpr hne, decide_eq_false hl]
  refine walk_then hp wBack hwf ⟨trivial, rfl, trivial⟩ rfl hm
    ⟨fun st ⟨hm1, hcs, hpc⟩ ↦ ?_, fun st ⟨hm1, hcs, hpc⟩ ↦ ?_, trivial⟩
  · have hl : i + 1 ≠ bs.length / 136 := by
      have := hc.symm.trans hcs.1
      simpa using this
    obtain ⟨d', pc⟩ := st
    obtain rfl : pc = Host.addrOf (k + 38) := hpc
    have hm1 : Match env wBack.S0 d' := hm1
    refine cont d' (by omega) ⟨h.fr.step g ((hm1.regs .rsp (.ptr 0 8) rfl).trans (eval_ptr h0 8))
      (hm1.regs .rbx (.reg .rbx) rfl) (hm1.regs .rbp (.reg .rbp) rfl)
      (walk_low g hm1 hwf h0 back_low.1) (hm1.kept_ro hwf) hm1.df, (hm1.regs .r12 _ rfl).trans h12,
      (hm1.regs .r13 (.reg .r13) rfl).trans h.r13, (hm1.regs .r14 (.reg .r14) rfl).trans h.r14,
      (hm1.regs .r15 (.reg .r15) rfl).trans h.r15, fun j hj ↦ ?_⟩
    rw [walk_fb hm1 h0 (by omega), back_state.1 j hj]
    exact h.st j hj
  · have hl : i + 1 = bs.length / 136 := by
      have := hc.symm.trans hcs.1
      simpa using this
    have hm1 : Match env wBack.S1 st.data := hm1
    have hst : ∀ j < 200, fb m0 st.data (8 + j) = fb m0 d (8 + j) := fun j hj ↦ by
      rw [walk_fb hm1 h0 (by omega), back_state.2 j hj]
      rfl
    have hcp : ∀ o o' t, o < 536 → t < 8 →
        findWrite 0 o wBack.S1.mem = some (.load 0 o' 8, t) → fb m0 st.data o = fb m0 d (o' + t) :=
      fun o o' t ho ht hw ↦ by
        rw [walk_fb hm1 h0 ho, hw]
        exact byteOf_frame ht
    obtain ⟨hc0, hc1, hc2, hc3⟩ := back_copies
    refine contE st ⟨hpc.1, hpc.2, ⟨h.fr.step g ((hm1.regs .rsp (.ptr 0 0) rfl).trans (eval_ptr h0 0))
      (hm1.regs .rbx (.reg .rbx) rfl) (hm1.regs .rbp (.reg .rbp) rfl)
      (walk_low g hm1 hwf h0 back_low.2) (hm1.kept_ro hwf) hm1.df, fun i hi ↦ ?_,
      (hm1.regs .r14 (.reg .r14) rfl).trans h.r14, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_,
      fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ fb_zero hm1 h0 (by omega) (back_blk j hj)⟩,
      (hm1.regs .rdi (.ptr 0 216) rfl).trans (eval_ptr h0 216),
      (hm1.regs .rsi (.reg .r15) rfl).trans h.r15, (hm1.regs .rdx (.reg .r14) rfl).trans h.r14⟩
    · rw [show reg st.data .r12 = env.load 0 120 8 from hm1.regs .r12 (.load 0 120 8) rfl,
        show 120 + i = 8 + (112 + i) by omega, hst _ (by omega),
        show 8 + (112 + i) = 120 + i by omega]
      exact byteOf_frame hi
    · rw [hcp _ _ _ (by omega) (by omega) (hc0 j hj), hst j (by omega),
        show 8 + 8 * (j / 8) + j % 8 = 8 + j by omega]
    · rw [hcp _ _ _ (by omega) (by omega) (hc1 j hj), show 40 + j = 8 + (32 + j) by omega,
        hst _ (by omega), show 40 + 8 * (j / 8) + j % 8 = 8 + (32 + j) by omega]
    · rw [hcp _ _ _ (by omega) (by omega) (hc2 j hj), show 72 + j = 8 + (64 + j) by omega,
        hst _ (by omega), show 72 + 8 * (j / 8) + j % 8 = 8 + (64 + j) by omega]
    · rw [hcp _ _ _ (by omega) (by omega) (hc3 j hj), show 104 + j = 8 + (96 + j) by omega,
        hst _ (by omega), show 104 + 8 * (j / 8) + j % 8 = 8 + (96 + j) by omega]
    · rw [hst j hj, ← hl]
      exact h.st j hj

/-- **From the entry to `memcpy`'s call.** -/
theorem blocks_run (hp : Placed code k) (hkf : VerifierKeccakFSpec)
    (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) {R : MachineState → Prop}
    (contE : ∀ st, Cp k S m0 bs st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hloop : ∀ n i d, i + (n + 1) = bs.length / 136 → Lp S m0 bs i i d →
      Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + 38)⟩ := by
    intro n
    induction n with
    | zero =>
      intro i d hn h
      exact loop_step hp hkf hpre g (by omega) h fun d' h' ↦
        back_step hp hpre g (by omega) h' (fun _ hlt _ ↦ absurd hlt (by omega)) contE
    | succ n ih =>
      intro i d hn h
      exact loop_step hp hkf hpre g (by omega) h fun d' h' ↦
        back_step hp hpre g (by omega) h' (fun d2 _ h2 ↦ ih (i + 1) d2 (by omega) h2) contE
  exact entry_step hp hpre g (fun d hpos h ↦ hloop (bs.length / 136 - 1) 0 d (by omega) h) contE

end

end ProverX64V3Clmul.Shim.ProgramNew.KeccakHash
