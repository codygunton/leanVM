module

public import ProverAsm.Bus.X64.VFold.FlState
public meta import ProverAsm.Bus.X64.VFold.FlState
public import ProverAsm.Bus.X64.VFold.Msg
public import ProverAsm.Bus.X64.Products.VMessage.Load.Test
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
import ProverAsm.Heavy

/-!
# `vertical::fold`'s task: the message's block

At `fk` the code tests whether group `g`'s block (`g >> shift`, `shift = loBits - 3`) is the
message's (ghost 33). If it is, the walk (`wFk`) goes on to `mq` (directive 1057); if not it calls
`Message::flush` on the message at 3232 and returns at `fl` (directive 1055), where the new block
(ghost 49, R14) is not yet stored at 3712 (ghost 33 still the old one). `fk_step`: at `mq` the message
is `vpreM` (`Message::add`'s first step), at `fl` it is `vpreM` but its block, the old one. The task's
other facts ride along as `Y` (`YKeep`: ghost 31 and memory off the task's stack).
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.ProductsInto (bshr beq64)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

sym_walk wFk := run code jumpTargets cuts fk.i fk.S

end

public section

theorem fk_mq : edgeOk2 σMq fk mq 15 wFk.S0 dirtyB = true ∧ (fk.dirty ++ dirtyB).all (covered σMq [] fk mq) = true := by
  heavy_decide

theorem fk_fl : callOk2 σFl [] resFl fk fl 15 wFk.S1 dirtyC [(8, 3232, 3232 + 480)] [] = true ∧
    (fk.dirty ++ dirtyB ++ [(8, 3232, 3232 + 480)]).all (covered σFl (exOf [] resFl) fk fl) = true := by
  heavy_decide

theorem fk_regs : wFk.S1.reg .rdi = some (.ptr 8 3232) ∧ wFk.S1.reg .rsp = some (.ptr 8 (-8)) := by
  heavy_decide

/-- The call to `flush` leaves the message's 496 bytes as `fk` has them. -/
theorem fk_free : ∀ q < 496, findWrite 8 (3232 + q) wFk.S1.mem = none := by
  heavy_decide

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- **The message's block** (`fk`): the group's block the message's, to `mq`; else `flush` of the
message at 3232, to `fl`. The task's other facts `Y` carried. -/
theorem fk_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sf : Nat} (hF : FlushSpecW C Sf) (hSf : Sf + 8888 ≤ S)
    {Y : (Nat → BitVec 64) → MachineData → Prop} (hY : YKeep S m0 Y) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) fk
      (fun g d => Pfk S inputs r dst i m0 g d ∧ (MsgQ (vmsgAt inputs r eq i (g 31).toNat) g ∧ Y g d)) g st) :
    Eventually C.tr (fun st =>
      AtCX k S inputs dst i m0 Y fl (fun S inputs dst i m0 => Pfl S inputs r eq dst i m0) st ∨
        AtCX k S inputs dst i m0 Y mq (fun S inputs dst i m0 => Pmq S inputs r eq dst i m0) st) st := by
  obtain ⟨hP, hQ, hy⟩ := hA.p
  obtain ⟨-, -, h21, -, -, h30, hM', -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  obtain ⟨-, -, h8, h9⟩ := regions_base (k := k) (c := fk) rfl g st.data
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hP.loc
  obtain ⟨-, -, hl3⟩ := id hP.loc
  have hsf := stack_facts hpre
  obtain ⟨h3, h67, -⟩ := eq_fits hpre
  let env := fk.envAt k g st.data
  let m := vmsgAt inputs r eq i (g 31).toNat
  have hb10 : env.base 10 = envW m0 1 := by
    rw [Env.base_eq (show env.regions[10]? = some (g 25, 80) from rfl), hP.eqh]
  have eS : shSym.eval env = BitVec.ofNat 64 (eq.loBits - 3) := shSym_eval hpre (by omega) hP.mem rfl hb10
  have hsh : BinOp.apply .shr .W64 (g 31) (shSym.eval env) =
      BitVec.ofNat 64 ((g 31).toNat / 2 ^ (eq.loBits - 3)) := by
    rw [eS, bshr _ (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      toNat_of (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (g 31).isLt)]
  have hBlt : m.block < 2 ^ 64 := hQ.blk ▸ (g 33).isLt
  have ec : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (g 31) (shSym.eval env)) (g 33) =
      decide ((g 31).toNat / 2 ^ (eq.loBits - 3) = m.block) := by
    rw [hsh, beq64, ofNat_toNat64 (g 33), hQ.blk]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun e => ofNat_inj (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (g 31).isLt) hBlt e, fun e => by rw [e]⟩
  have e48 : ∀ G : Nat → BitVec 64, G 48 = shSym.eval env → (G 48).toNat = eq.loBits - 3 := fun G h => by
    rw [h, eS, toNat_of (by omega)]
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wFk ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the group's block the message's
    have c := hc.1
    change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (g 31) (shSym.eval env)) (g 33) = true at c
    rw [ec, decide_eq_true_eq] at c
    have hkeep : ∀ j, j ≠ 48 → gOf σMq env j = g j := fun j hj => sv_keep (σMq_none hj)
    refine .done _ (.inr (to_loop hpre hS rfl rfl rfl hA hP.toPh (σ := σMq) (fun j hj => σMq_none (by omega))
      (σMq_none (by decide)) (fun j hj => σMq_none (by omega)) rfl rfl rfl fk_mq.1 fk_mq.2 hm hpc hY.x hy
      (P' := Pmq S inputs r eq dst i m0) fun hPh => ⟨⟨hPh, ?_⟩, e48 _ rfl, ?_⟩))
    · have e : stG (gOf σMq env) 200 = stG g 200 := funext fun v => funext fun kk => funext fun jj =>
        hkeep _ (by omega : 200 + (12 * v.val + 4 * kk.val + jj.val) ≠ 48)
      rw [hkeep 31 (by decide), e]
      exact hP.grp
    · rw [hkeep 31 (by decide)]
      have hpm : vpreM inputs r eq i (g 31).toNat = m := by simp [vpreM, m, c]
      rw [hpm]
      exact hQ.keep (hkeep 33 (by decide)) fun j _ => hkeep _ (by omega)
  · -- `flush`
    have c := hc.1
    change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (g 31) (shSym.eval env)) (g 33) = false at c
    rw [ec, decide_eq_false_iff_not] at c
    obtain ⟨rdi, rsp⟩ := fk_regs
    have l8 : (g 23 - BitVec.ofNat 64 8).toNat = (g 23).toNat - 8 := toNat_sub_ofNat (by omega)
    have eo : (g 23 + BitVec.ofNat 64 3232).toNat = (g 23).toNat + 3232 := toNat_add_ofNat _ _ (by omega)
    have hrdi : reg st1.data .rdi = g 23 + BitVec.ofNat 64 3232 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi]
      show env.base 8 + BitVec.ofInt 64 3232 = _
      rw [Env.base_eq h8]; rfl
    have hrsp : rspOf st1.data = g 23 - BitVec.ofNat 64 8 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ rsp, alias_ret (k := k) (c := fk) rfl hP.ret st.data,
        Env.base_eq h9, hP.ret, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hw : writesWithin wFk.S1 dirtyC = true := by
      have hok := fk_fl.1
      simp only [callOk2, Bool.and_eq_true] at hok
      exact hok.1.1.1.1.2
    have hM1 : Mem S inputs dst i m0 st1.data := mem_dirtyC hpre hS rfl hA hP.toBase hm nil_W hw
    -- the message's words at the call
    have hbyte : ∀ q < 62, ∀ t < 8, st1.data.dmem.get? (g 23 + BitVec.ofNat 64 3232 + BitVec.ofNat 64 (8 * q + t)) =
        some (Sym.byteOf ((msgV q).eval env) t) := by
      intro q hq t ht
      rw [addr_add, hm.mem 8 (g 23) 8768 h8 _ (by omega)]
      unfold memByte
      rw [fk_free _ (by omega), ← Env.base_eq h8, show 3232 + (8 * q + t) = 3232 + 8 * q + t by omega]
      exact hA.m.known _ (msgV_mem q hq) t ht
    have hv : ∀ q < 62, (msgV q).eval env = msgGh g (Products.VMessage.msgG q) := by
      intro q hq
      by_cases h60 : q < 60
      · rw [show msgV q = .var (100 + q) from ite_eq_left h60, show Products.VMessage.msgG q = 300 + q from ite_eq_left h60]
        show g (100 + q) = msgGh g (300 + q)
        simp only [msgGh, show 300 + q ≠ 24 by omega, show 300 + q ≠ 23 by omega, ite_false,
          show 300 + q - 200 = 100 + q by omega]
      · by_cases h61 : q = 60
        · subst h61
          rfl
        · obtain rfl : q = 61 := by omega
          show env.base 10 + BitVec.ofInt 64 0 = g 25
          rw [Env.base_eq (show env.regions[10]? = some (g 25, 80) from rfl), show BitVec.ofInt 64 0 = 0#64 from rfl,
            BitVec.add_zero]
    have hb' : ∀ q < 62, ∀ t < 8, st1.data.dmem.get? (g 23 + BitVec.ofNat 64 3232 + BitVec.ofNat 64 (8 * q + t)) =
        some (Sym.byteOf (msgGh g (Products.VMessage.msgG q)) t) := fun q hq t ht => by
      rw [hbyte q hq t ht, hv q hq]
    obtain ⟨hMA, hE⟩ := Products.VMessage.msg_words hb' (msgGh_acc hQ)
      (fun j hj => by
        simp only [msgGh, show 348 + j ≠ 24 by omega, show 348 + j ≠ 23 by omega, ite_false,
          show 348 + j - 200 = 148 + j by omega]
        exact hQ.tot j hj) hQ.blk (by rw [eo]; omega)
    have hk1 : ∀ a, inp a → st1.data.dmem.get? a = m0.dmem.get? a := fun a ha => byte_now hpre (by omega) hM1 ha
    have hlt := vmsgAt_block_lt hpre hP.toPh
    let P' : (Nat → BitVec 64) → MachineData → Prop := fun G d => Pfl S inputs r eq dst i m0 G d ∧ Y G d
    refine Eventually.monoR (loc_call hpre hS (Sm := Sf) (l := flushLabel) (Pc := FlushPre Sf eq m)
      (Qc := FlushPost Sf eq m) (hF eq m) hSf (A := fk) (B := fl) rfl rfl
      hA hP.toBase hm hpc (fun q hq => flushW_sub rfl hq) (o := 3232) (n := 480) (N := 480) (by decide) le_rfl hrdi hrsp ?_ ?_ (σ := σFl) (res := [])
      (resM := resFl) (p := 15) (P' := P') nil_W fk_fl.1 fk_fl.2 ?_) fun st2 h => .inl ⟨_, h⟩
    · intro hstk _ _ _ _ _
      obtain ⟨hl1, hl2, -⟩ := id hP.loc
      have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
      obtain ⟨hnwE, hapE⟩ := splitEq_apart hpre (by omega) (a := g 23 + BitVec.ofNat 64 3232)
        (by rw [eo]; omega) (by rw [eo]; omega)
      obtain ⟨htab, haptab⟩ := TaskPre.flush_tables hpre.1 outs_pos (Sf := Sf) hM1 hk0
        (by rw [hrsp, l8]; omega) (by rw [hrsp, l8]; omega) (a := g 23 + BitVec.ofNat 64 3232)
        (by rw [eo]; omega) (by rw [eo]; omega)
      refine ⟨hstk, by rw [hrdi]; exact hMA, by rw [hrdi, eo]; omega, hlt,
        ⟨envW m0 1, ?_, (splitEq_now hpre hk1).1, hnwE, by rw [hrdi]; exact hapE, ?_⟩, ⟨?_, ?_⟩, htab,
        by rw [hrdi]; exact haptab⟩
      · rw [hrdi]
        have := hE
        simp only [msgGh, show (23 : Nat) ≠ 24 by decide, ite_false, ite_true] at this
        rwa [hP.eqh] at this
      · rintro p ⟨q, hq, hin⟩ hin2
        have hinp := (splitEq_now hpre hk1).2 q p hq hin
        apply (inp_off hpre (by omega) hinp).1
        rw [scratchRet_iff hpre]
        rw [hrdi, inRange_iff (by rw [eo]; omega), eo] at hin2
        omega
      · unfold NoWrap; rw [hrdi, eo]; omega
      · unfold Apart
        rw [hrdi, hrsp, eo, toNat_sub_ofNat (by rw [l8]; omega), l8]
        omega
    · rintro m' ⟨-, hso, hsv, hdf⟩
      exact ⟨hso, hsv.2, hsv.1, by rw [hdf]; exact hm.df.trans hP.df⟩
    · intro st2 hq hM2 hdf2 hout
      obtain ⟨hMA2, -, -, -⟩ := hq
      rw [hrdi] at hMA2
      have low : ∀ j, j ≠ 48 → j ≠ 49 → (j < 100 ∨ 160 ≤ j) → gC σFl [] resFl env st2.data j = g j :=
        fun j h1 h2 h3 => Products.VMessage.gC_low (resFl_none h3) (σFl_none h1 h2)
      have hPh := hP.toPh.keep hM2 hdf2 (fun j hj => low j (by omega) (by omega) (by omega))
        (low 99 (by decide) (by decide) (by decide))
      obtain ⟨hfr, hal, hbd⟩ := loop_post hpre (B := fl) (k := k) rfl rfl rfl hPh
        (by rw [low 21 (by decide) (by decide) (by decide)]; exact h21)
        (by rw [low 30 (by decide) (by decide) (by decide)]; exact h30)
      have e31 : gC σFl [] resFl env st2.data 31 = g 31 := low 31 (by decide) (by decide) (by decide)
      have hres : ∀ q < 60, gC σFl [] resFl env st2.data (100 + q) =
          word st2.data.dmem (g 23 + BitVec.ofNat 64 3232 + BitVec.ofNat 64 (8 * q)) := fun q hq => by
        rw [Products.VMessage.gC_res (resFl_find q hq), Env.base_eq h8, addr_add]
      -- the flushed message
      have hfl : MsgQ (Vertical.Message.flush eq m) (gC σFl [] resFl env st2.data) := by
        refine ⟨by rw [low 33 (by decide) (by decide) (by decide)]; exact hQ.blk, fun kk hk cc hc => ?_, fun j hj => ?_⟩
        · obtain ⟨w, hw', hred⟩ := words_of_sum4 (hMA2.1 ⟨kk, hk⟩)
          have gw : ∀ q (hq : q < 4), gC σFl [] resFl env st2.data (100 + 12 * kk + 4 * cc + q) = w ⟨cc, hc⟩ ⟨q, hq⟩ :=
            fun q hq => by
              rw [show 100 + 12 * kk + 4 * cc + q = 100 + (12 * kk + 4 * cc + q) by omega, hres _ (by omega)]
              apply ProverAsm.Commit.X64.word_of_bytes
              intro t ht
              have := hw' ⟨cc, hc⟩ ⟨q, hq⟩ t ht
              simp only [off] at this
              rw [addr_add, addr_add, show 8 * (12 * kk + 4 * cc + q) + t = 96 * kk + (32 * cc + 8 * q + t) by omega,
                ← addr_add, ← addr_add]
              exact this
          refine ⟨_, _, _, _, accGhostV kk hk cc hc 0 (by decide), accGhostV kk hk cc hc 1 (by decide),
            accGhostV kk hk cc hc 2 (by decide), accGhostV kk hk cc hc 3 (by decide), ?_⟩
          rw [gw 0 (by decide), gw 1 (by decide), gw 2 (by decide), gw 3 (by decide)]
          simp only [Products.VMessage.msgN, hk, dite_true]
          exact hred ⟨cc, hc⟩
        · rw [show 148 + j = 100 + (48 + j) by omega, hres _ (by omega),
            show 8 * (48 + j) = 384 + (24 * (j / 3) + 8 * (j % 3)) by omega]
          have := Products.VMessage.word_of_esAt hMA2.2.1 (e := j / 3) (c := j % 3) (by simp; omega) (by omega)
          simp only [off] at this
          rw [addr_add (g 23 + BitVec.ofNat 64 3232) 384] at this
          rw [this, List.getElem_ofFn]
      have hpm : { vpreM inputs r eq i (g 31).toNat with block := m.block } = Vertical.Message.flush eq m := by
        simp [vpreM, m, c, Vertical.Message.flush]
      refine ⟨hfr, hal, hbd, ⟨⟨⟨hPh, ?_⟩, e48 _ rfl, ?_, ?_⟩, ?_⟩⟩
      · have e : stG (gC σFl [] resFl env st2.data) 200 = stG g 200 := funext fun v => funext fun kk => funext fun jj =>
          low (200 + (12 * v.val + 4 * kk.val + jj.val)) (by omega) (by omega) (by omega)
        rw [e31, e]
        exact hP.grp
      · rw [e31]
        show MsgQ { vpreM inputs r eq i (g 31).toNat with block := m.block } _
        rw [hpm]
        exact hfl
      · rw [e31, Products.VMessage.gC_sym (resFl_none (by decide)) (rfl : σFl.lookup 49 = _)]
        show (BinOp.apply .shr .W64 (g 31) (shSym.eval env)).toNat = _
        rw [hsh, toNat_of (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (g 31).isLt)]
        simp [vpreM, m, c]
      · exact hY _ _ _ _ hy e31 (stk_call hpre hS rfl hA hP.toBase hm hw (o := 3232) (n := 480) (by decide) hout)

end

end

end ProverAsm.Bus.X64.VFold
