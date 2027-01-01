module

public import ProverX64V3Clmul.Ntt.GatheredRun.ReplWalks
public import ProverX64V3Clmul.Ntt.GatheredRun.SrcGather
public import ProverAsm.Runtime.X64.CallRule
import all ProverX64V3Clmul.Ntt.GatheredRun.ReplWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.CopyWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for replicas: a row gathered into the scratch

A task copies its rows of a block to the scratch, one call of `memcpy` a row, from 245 on. `GatherEnv` and `Filled` are
those of a source in place.

- `row_copy`: a call of `memcpy` for a row.
- `repl_row`: from the head of a row (245) to the return of its call (253).
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet

set_option Elab.async false

@[expose] public section

/-- **At row `i`** (245), from the memory `d0`. -/
structure RRow (d0 : DataMem) (x s b : BitVec 64) (R n I S i : Nat) (m : MachineData) : Prop where
  rsp : reg m .rsp = b + 8#64
  r12 : reg m .r12 = BitVec.ofNat 64 (n * (R - i))
  r13 : reg m .r13 = s + BitVec.ofNat 64 (i * (8 * n))
  r14 : reg m .r14 = BitVec.ofNat 64 n
  r15 : reg m .r15 = x + BitVec.ofNat 64 (i * I)
  rbx : reg m .rbx = BitVec.ofNat 64 I
  df : m.df = false
  mem : Filled d0 m.dmem x s b (8 * n) I S i

/-- **At the return of the call for row `i`** (253). -/
structure RRet (d0 : DataMem) (x s b : BitVec 64) (R n I S i : Nat) (m : MachineData) : Prop where
  rsp : reg m .rsp = b + 8#64
  r12 : reg m .r12 = BitVec.ofNat 64 (n * (R - (i + 1)))
  r13 : reg m .r13 = s + BitVec.ofNat 64 (i * (8 * n))
  r14 : reg m .r14 = BitVec.ofNat 64 n
  r15 : reg m .r15 = x + BitVec.ofNat 64 (i * I)
  rbx : reg m .rbx = BitVec.ofNat 64 I
  rbp : reg m .rbp = BitVec.ofNat 64 (8 * n)
  df : m.df = false
  mem : Filled d0 m.dmem x s b (8 * n) I S (i + 1)

end

public section

variable {d0 : DataMem} {x s b : BitVec 64} {R n I S : Nat} {Stk Rd Wr : BitVec 64 → Prop}

/-- The bytes of a row are below `2 ^ 64`. -/
theorem GatherEnv.row_lt (E : GatherEnv d0 x s b R n I S Stk Rd Wr) (hR : 0 < R) : 8 * n < 2 ^ 64 := by
  have hsn := E.snw
  have e2 : 1 * (8 * n) ≤ R * (8 * n) := Nat.mul_le_mul_right _ hR
  rcases Nat.eq_or_lt_of_le (show 8 * n ≤ 2 ^ 64 by omega) with e | e
  · -- a group from address 0 has the frame in it
    exfalso
    refine (E.sacc b ?_).2 ?_
    · have hs0 : s.toNat = 0 := by omega
      have hb := b.isLt
      rw [NativeRustcX64.Sym.inRange_iff hsn]
      omega
    · have h := E.stk _ (stk_frame b S (o := 0) (by decide))
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  · exact e

section
variable [Host] {k : Nat} {rt : Runtime}

/-- **A call of `memcpy` for row `i`**, from the memory `d` before the call's way. -/
theorem row_copy (hS : rt.budget ≤ S) (E : GatherEnv d0 x s b R n I S Stk Rd Wr) {i : Nat} (hi : i < R) {d : DataMem}
    {s1 : MachineState} {ret : Int64} (M : Filled d0 d x s b (8 * n) I S i) (hk1 : Kept d s1.data.dmem)
    (e1 : SameOutside d s1.data.dmem (InRange (b - BitVec.ofNat 64 S) (S + 8))) (hpc1 : s1.pc = Kraken.label! "memcpy")
    (hret : retOf s1.data = ret) (hsp : rspOf s1.data = b)
    (hdi : reg s1.data .rdi = s + BitVec.ofNat 64 (i * (8 * n)))
    (hsi : reg s1.data .rsi = x + BitVec.ofNat 64 (i * I)) (hdx : (reg s1.data .rdx).toNat = 8 * n)
    (hdf : s1.data.df = false) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (fun s2 => s2.pc = ret ∧ reg s2.data .rsp = b + 8#64 ∧
      (∀ r, calleeSaved r = true → reg s2.data r = reg s1.data r) ∧ s2.data.df = false ∧
      Filled d0 s2.data.dmem x s b (8 * n) I S (i + 1)) s1 := by
  have h1 := E.low
  have h2 := E.high
  have hsn := E.snw
  have hn0 := E.pos
  have q1 : (i + 1) * (8 * n) = i * (8 * n) + 8 * n := Nat.succ_mul i (8 * n)
  have q2 : (i + 1) * (8 * n) ≤ R * (8 * n) := Nat.mul_le_mul_right _ hi
  -- the callee's stack
  have stkS : ∀ p, scratchRet s1.data S p → InRange (b - BitVec.ofNat 64 S) (S + 8) p := fun p hp => by
    unfold scratchRet at hp
    rwa [hsp] at hp
  have hsok : StackOk s1.data S := by
    refine ⟨by rw [hsp]; exact h1, by rw [hsp]; omega, fun j hj => hk1 _ (M.kept _ ?_)⟩
    rw [hsp]
    exact E.fmap j (by omega)
  -- the row's bytes, in the group and in the window
  have hin : ∀ q, InRange (s + BitVec.ofNat 64 (i * (8 * n))) (8 * n) q → InRange s (R * (8 * n)) q := fun q hq =>
    inRange_part (by omega) hq
  have rin : ∀ j < 8 * n, InRange (x + BitVec.ofNat 64 (i * I)) (8 * n)
      (x + BitVec.ofNat 64 (i * I) + BitVec.ofNat 64 j) := fun j hj => ProverAsm.Runtime.inRange_ofLt hj
  have smp : ∀ j < 8 * n, (s1.data.dmem.get? (x + BitVec.ofNat 64 (i * I) + BitVec.ofNat 64 j)).isSome :=
    fun j hj => hk1 _ (M.kept _ (E.rmap i hi j hj))
  have loff : ∀ j < 8 * n, ¬ InRange (b - BitVec.ofNat 64 S) (S + 8)
      (s + BitVec.ofNat 64 (i * (8 * n)) + BitVec.ofNat 64 j) := fun j hj h' =>
    (E.sacc _ (hin _ (ProverAsm.Runtime.inRange_ofLt hj))).2 (E.stk _ (call_in h'))
  have hpos : 0 < 8 * n := by omega
  have hpre : MemcpyPre s1.data ∧ StackOk s1.data S ∧ CallRule s1.data ∧
      (∀ p, InRange (reg s1.data .rsi) (reg s1.data .rdx).toNat p ∨ scratchRet s1.data S p → Rd p) ∧
      ∀ p, InRange (reg s1.data .rdi) (reg s1.data .rdx).toNat p ∨ scratchRet s1.data S p → Wr p := by
    refine ⟨⟨ProverX64V3Clmul.Runtime.StackOk.mono hsok (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩, hsok, .of (by rw [hsp]; exact E.al) hdf,
      fun p hp => ?_, fun p hp => ?_⟩
    · show Mapped s1.data.dmem (reg s1.data .rdi) (reg s1.data .rdx).toNat
      rw [hdi, hdx]
      exact fun j hj => hk1 _ (M.kept _ (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact E.smap _ (by omega)))
    · show Mapped s1.data.dmem (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [hsi, hdx]
      exact smp
    · show NoWrap (reg s1.data .rdi) (reg s1.data .rdx).toNat
      rw [hdi, hdx]
      unfold NoWrap
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    · show NoWrap (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [hsi, hdx]
      exact E.rnw i hi
    · show Apart (reg s1.data .rdi) (reg s1.data .rdx).toNat (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [hdi, hsi, hdx]
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange hpos hpos fun j hj h' =>
        (E.racc i hi _ (rin j hj)).2.2 (hin _ h')
    · show Apart (reg s1.data .rdi) (reg s1.data .rdx).toNat (rspOf s1.data) 8
      rw [hdi, hdx, hsp]
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange hpos (by decide) fun j hj h' =>
        (E.sacc _ (hin _ h')).2 (E.stk _ (stk_frame b S (by omega)))
    · rcases hp with hp | hp
      · rw [hsi, hdx] at hp
        exact (E.racc i hi p hp).1
      · exact (E.facc p (E.stk p (call_in (stkS p hp)))).1
    · rcases hp with hp | hp
      · rw [hdi, hdx] at hp
        exact (E.sacc p (hin p hp)).1
      · exact (E.facc p (E.stk p (call_in (stkS p hp)))).2
  have hcall := X64.memcpyR_claim (Rd := Rd) (Wr := Wr) hS s1.data hpre
  have es : (⟨s1.data, Kraken.label! "memcpy"⟩ : MachineState) = s1 := by
    show _ = (⟨s1.data, s1.pc⟩ : MachineState)
    rw [hpc1]
  rw [es] at hcall
  refine Eventually.monoR hcall fun s2 h => ?_
  obtain ⟨hpc2, hsp2, hU, hdf2⟩ := h
  obtain ⟨hcp, hso, hk2, hsv⟩ := ProverAsm.Witness.X64.Tramp.Copied.of_memcpy hU (by rw [hsi, hdx]; exact smp) (by
    rw [hdi, hdx]
    exact fun j hj h' => loff j hj (stkS _ (BarFix.toRet h')))
  rw [hdi, hsi, hdx] at hcp
  rw [hdi, hdx] at hso
  refine ⟨hpc2.trans hret, hsp2.trans (by rw [hsp]), hsv, hdf2, M.next E hi (fun j hj => ?_) (fun p hp => ?_)
    fun p hp => hk2 p (hk1 p hp)⟩
  · rw [hcp j hj]
    exact e1 _ fun h' => (E.racc i hi _ (rin j hj)).2.1 (E.stk _ (call_in h'))
  · exact (hso p fun h' => hp (h'.imp_right fun h' => stkS p (BarFix.toRet h'))).trans (e1 p fun h' => hp (.inr h'))

/-- **From the head of a row to the return of its call.** -/
theorem repl_row (hS : rt.budget ≤ S) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (E : GatherEnv d0 x s b R n I S Stk Rd Wr)
    (hgot : WordAt d0 (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat) (hgnw : NoWrap (gotAddr "memcpy") 8)
    (hgoff : ∀ q, InRange (gotAddr "memcpy") 8 q → Rd q ∧ ¬ Stk q ∧ ¬ InRange s (R * (8 * n)) q) {i : Nat}
    (hi : i < R) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 245)) (A : RRow d0 x s b R n I S i st.data) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (fun s2 => s2.pc = Host.addrOf (k + 253) ∧
      RRet d0 x s b R n I S i s2.data) st := by
  obtain ⟨S1, hw, hs, hr⟩ := wRRow_run
  obtain ⟨-, gw, gm⟩ := slots_get hs
  have gm : ProverX64V3Clmul.Runtime.keepsOff 0 520 [(0, 8)] S1.mem = true := gm
  simp only [regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hr
  have h2 := E.high
  have hn64 := E.row_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
  have hfm : Mapped st.data.dmem b 520 := fun j hj => A.mem.kept _ (by
    rw [frame_shift b S j]
    exact E.fmap _ (by omega))
  have hle : i * (8 * n) ≤ R * (8 * n) := Nat.mul_le_mul_right _ (Nat.le_of_lt hi)
  have hgw : WordAt st.data.dmem (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat :=
    hgot.of_agree fun j hj => A.mem.same _ fun h => by
      obtain ⟨-, o2, o3⟩ := hgoff _ (ProverAsm.Runtime.inRange_ofLt hj)
      exact h.elim (fun h => o3 (Nat.lt_of_lt_of_le h hle)) fun h => o2 (E.stk _ (call_in h))
  have hwf : (envLC b st.data (Host.addrOf (k + 253)).toBitVec).WFRo := by
    refine Env.wf_of_ro ⟨⟨hfm, h2⟩, ⟨hgw.1, hgnw⟩, trivial⟩ fun r r' a a' m m' hr hne e1 e2 => ?_
    have h3 : r < 2 := (List.getElem?_eq_some_iff.mp e1).1
    have h3' : r' < 2 := (List.getElem?_eq_some_iff.mp e2).1
    rcases (show r = 1 ∨ (r = 0 ∧ r' = 1) by omega) with rfl | ⟨rfl, rfl⟩
    · exact absurd List.mem_cons_self hr
    · cases e1
      cases e2
      refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin => ?_
      refine (hgoff _ (ProverAsm.Runtime.inRange_ofLt hj)).2.1 (E.stk _ ?_)
      have hlt : (gotAddr "memcpy" + BitVec.ofNat 64 j - b).toNat < 520 := hin
      rw [← BarFix.at_off b (gotAddr "memcpy" + BitVec.ofNat 64 j)]
      exact stk_frame b S hlt
  have hm0 : Match (envLC b st.data (Host.addrOf (k + 253)).toBitVec) sLineC st.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨A.rsp, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  have hcallee : (envLC b st.data (Host.addrOf (k + 253)).toBitVec).load 1 0 8 = (Kraken.label! "memcpy").toBitVec := by
    have e : (envLC b st.data (Host.addrOf (k + 253)).toBitVec).load 1 0 8 =
        BitVec.ofNat 64 (Kraken.label! "memcpy").toBitVec.toNat := ProverX64V3Clmul.Trace.eval_load (by
      show WordAt st.data.dmem (gotAddr "memcpy" + BitVec.ofNat 64 0) 8 _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hgw)
    rw [e]
    exact ProverX64V3Clmul.Trace.ofNat_toNat' _
  have stkF : ∀ j < 520, Rd (b + BitVec.ofNat 64 j) ∧ Wr (b + BitVec.ofNat 64 j) := fun j hj =>
    E.facc _ (E.stk _ (stk_frame b S hj))
  refine (toRun (walk_thenAcc (Rd := Rd) (Wr := Wr) (R := fun s1 =>
    Match (envLC b st.data (Host.addrOf (k + 253)).toBitVec) S1 s1.data ∧ s1.pc = Kraken.label! "memcpy" ∧
      retOf s1.data = Host.addrOf (k + 253)) hk hw hwf ⟨rfl, trivial⟩ (fun r a m hb j hj => ?_)
    (fun r a m hb hr j hj => ?_) hpc hm0 ⟨?_, trivial⟩)).bindR ?_
  · rcases r with _ | _ | r
    · cases hb
      exact (stkF j hj).1
    · cases hb
      exact (hgoff _ (ProverAsm.Runtime.inRange_ofLt hj)).1
    · simp [envLC, Env.ofMachine] at hb
  · rcases r with _ | _ | r
    · cases hb
      exact (stkF j hj).2
    · exact absurd List.mem_cons_self hr
    · simp [envLC, Env.ofMachine] at hb
  · rintro s1 ⟨hm, -, hp⟩
    refine .done _ ⟨hm, ?_, hp.2⟩
    have e : s1.pc = Int64.ofBitVec ((envLC b st.data (Host.addrOf (k + 253)).toBitVec).load 1 0 8) := hp.1
    rw [e, hcallee]
    exact Int64.ofBitVec_toBitVec _
  rintro s1 ⟨hm, hpc1, hret⟩
  have hb0 : (envLC b st.data (Host.addrOf (k + 253)).toBitVec).regions[0]? = some (b, 520) := rfl
  -- a row's bytes, as the code computes them
  have hrow : (Sym.bin .mul .W64 (.reg .r14) (.lit 8)).eval (envLC b st.data (Host.addrOf (k + 253)).toBitVec) =
      BitVec.ofNat 64 (8 * n) := by
    show BinOp.apply .mul .W64 (reg st.data .r14) (BitVec.ofNat 64 8) = _
    rw [A.r14]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  -- the walk writes the return address only
  have e1 : SameOutside st.data.dmem s1.data.dmem (InRange (b - BitVec.ofNat 64 S) (S + 8)) := fun p hp => by
    by_cases hin : InRange b 520 p
    · rw [← BarFix.at_off b p] at hp ⊢
      refine keep_byte hm hb0 gm hin ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro ab rfl ⟨-, h8⟩
      have h8 : (p - b).toNat < 8 := h8
      refine hp ?_
      rw [frame_shift b S]
      exact ProverAsm.Runtime.inRange_ofLt (by omega)
    · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gw fun r hr a m hb hin' => ?_
      obtain rfl := List.mem_singleton.mp hr
      rw [hb0] at hb
      cases hb
      exact hin hin'
  refine Eventually.monoR (row_copy hS E hi A.mem (hm.kept_ro hwf) e1 hpc1 hret
    ((hm.regs .rsp _ g1).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _)) ((hm.regs .rdi _ g3).trans A.r13)
    ((hm.regs .rsi _ g4).trans A.r15) (by
      rw [show reg s1.data .rdx = _ from (hm.regs .rdx _ g5).trans hrow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64])
    (hm.df.trans A.df)) fun s2 ⟨hpc2, hsp2, hsv, hdf2, M⟩ => ?_
  refine ⟨hpc2, hsp2, (hsv .r12 rfl).trans ((hm.regs .r12 _ g2).trans ?_),
    (hsv .r13 rfl).trans ((hm.regs .r13 _ g8).trans A.r13), (hsv .r14 rfl).trans ((hm.regs .r14 _ g7).trans A.r14),
    (hsv .r15 rfl).trans ((hm.regs .r15 _ g9).trans A.r15), (hsv .rbx rfl).trans ((hm.regs .rbx _ g10).trans A.rbx),
    (hsv .rbp rfl).trans ((hm.regs .rbp _ g6).trans hrow), hdf2, M⟩
  show BinOp.apply .sub .W64 (reg st.data .r12) (reg st.data .r14) = _
  rw [A.r12, A.r14]
  exact sub_step hi

end

end

#guard_axioms repl_row

end ProverX64V3Clmul.Ntt.GatheredRun
