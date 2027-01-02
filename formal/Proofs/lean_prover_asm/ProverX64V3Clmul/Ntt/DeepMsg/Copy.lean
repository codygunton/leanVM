module

public import ProverX64V3Clmul.Ntt.DeepMsg.Head
public import ProverX64V3Clmul.Ntt.DeepMsg.Place
public import ProverAsm.Witness.X64.Tramp.Stream
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`'s closure on the pool: the copy of the replicas

- `copy_call`: from 158 to `memcpy`'s return (169). One more replica is in the lines.
- `copy_turn`: a turn of the loop, to the next one or to the source (`AtSrc`). `copies_run`: the whole loop.
- `src_run`: from the head to the source, with or without the copy.
-/

namespace ProverX64V3Clmul.Ntt.DeepMsg

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun lines_words scratchF_congr)
open ProverX64V3Clmul.Ntt.Deep (wenv wenv_wf1 regs_get slots_leaf same_leaf load_addr ofInt_zero toNat_ofNat_lt)

set_option Elab.async false

@[expose] public section

/-- **At `memcpy`'s return** (169), with `j + 1` replicas in the lines. -/
structure AtCopied [Host] (k : Nat) (D : Disp) (x : MsgArgs) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (line : BitVec 64 × Nat) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 169)
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  rbx : reg st.data .rbx = BitVec.ofNat 64 x.msg.length
  r13 : reg st.data .r13 = line.1 + BitVec.ofNat 64 (8 * (j * x.msg.length))
  rbp : reg st.data .rbp = BitVec.ofNat 64 (x.chunk - j * x.msg.length)
  r14 : reg st.data .r14 = BitVec.ofNat 64 x.msg.length
  r15 : reg st.data .r15 = BitVec.ofNat 64 x.chunk
  task : WordAt st.data.dmem (fr m0 32) 8 (BitVec.ofNat 64 i).toNat
  loop : Loop x m0 (cellOf D c) tk line st.data.dmem
  rows : Copies x line.1 (j + 1) st.data.dmem

end

public section

section
variable [Host] {Loc : Type} {D : Disp} {x : MsgArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {c : Claim} {m0 : MachineData} {γ : Ghost} {d d' : DataMem} {st : MachineState} {i j : Nat} {line : BitVec 64 × Nat}
  {tk : List (BitVec 64 × Nat)}

omit [Host] in
/-- A replica of the task is in the task's words. -/
theorem MsgArgs.Shape.rep_le (h : x.Shape) (hj : j < x.reps) :
    j * x.msg.length + x.msg.length ≤ x.chunk := by
  rw [h.chunk_reps, ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hj

omit [Host] in
/-- A task's words are in the worker's lines. -/
theorem Loop.fit (h : Loop x m0 (cellOf D c) tk line d) : 8 * x.chunk ≤ 64 * line.2 ∧
    line.1.toNat + 64 * line.2 ≤ 2 ^ 64 ∧ Mapped d line.1 (64 * line.2) := by
  obtain ⟨len, h1, h2⟩ := h.scr
  have := h1.2.2.2.1.2
  exact ⟨by omega, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1⟩

/-- **A call of `memcpy`**: one replica more. -/
theorem copy_call (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (ht : γ.tok c.worker = lineTok line)
    (hj : j < x.reps) (A : AtCopy k D x c m0 i tk line j st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧ AtCopied k D x c m0 i tk line j s) st := by
  have hsh := C.at_.shape
  have h0 := C.pre.stack
  have hroom : D.rt.budget + 240 ≤ D.S := Nat.le_trans (by omega) C.at_.roomRt
  have hcp := hsh.chunk_le
  have hmp := hsh.len_pos
  have hrep := hsh.rep_le hj
  obtain ⟨f1, f2, f3⟩ := A.loop.fit
  have hgm : "memcpy" ∈ runtimeSyms := by decide
  obtain ⟨g1, g2, -⟩ := C.ghost.1.2.2.1 _ hgm
  have hgo : ∀ q, InRange (gotAddr "memcpy") 8 q → ¬ Wr0 D c m0 γ q := fun q hq hj => by
    refine (C.facts hj).2.2.2 _ hgm _ hq ?_
    rw [BarFix.at_off]
    exact BarFix.self q
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data [(fr m0 0, 248), (gotAddr "memcpy", 8)] [1] (fun _ => 0)
    (Host.addrOf (k + 169)).toBitVec := ⟨_, rfl⟩
  have hwf : E.WFRo := by
    rw [hE]
    refine wenv_wf1 (fun p hp => ?_) (fun r h1 h2 => ?_) fun p hp => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact C.frame_reg
      · exact ⟨g1.1, g2⟩
    · simp only [List.length_cons, List.length_nil] at h2
      rw [List.mem_singleton]
      omega
    · rw [List.mem_singleton] at hp
      subst hp
      exact C.frame_apart (show 0 < 8 by decide) fun q hq h' => hgo q hq (jWr_stk h')
  have hr : ∀ r, E.regs r = reg st.data r := fun r => by rw [hE]; rfl
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have hb0 : E.regions[0]? = some (fr m0 0, 248) := by rw [hE]; rfl
  have fl : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ bodyW x m0 (cellOf D c) line.1 → E.load 0 o 8 = v := fun h => by
    rw [hE]
    exact A.loop.frame.load rfl h
  have l40 : E.load 0 40 8 = BitVec.ofNat 64 x.msg.length := fl (by simp [bodyW, headW, proW])
  have l88 : E.load 0 88 8 = x.mp := fl (by simp [bodyW, headW, proW])
  have l3 : E.load 1 0 8 = (Kraken.label! "memcpy").toBitVec := by
    rw [hE]
    refine load_addr ?_
    show WordAt st.data.dmem (gotAddr "memcpy" + BitVec.ofNat 64 0) 8 _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact g1
  have hm : Match E sK st.data := by
    subst hE
    exact match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨A.rsp.trans (fr_add m0 0 8).symm, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  have tm : (BitVec.ofNat 64 x.msg.length).toNat = x.msg.length := toNat_ofNat_lt (by omega)
  -- each turn copies the whole message
  have hturn : turnM.eval E = BitVec.ofNat 64 x.msg.length := by
    show (if (low .W64 (E.regs .r14)).ult (low .W64 (E.regs .rbp)) then E.regs .r14 else E.regs .rbp) = _
    rw [low_W64, low_W64, hr, hr, A.r14, A.rbp]
    by_cases h : x.msg.length < x.chunk - j * x.msg.length
    · rw [show (BitVec.ofNat 64 x.msg.length).ult (BitVec.ofNat 64 (x.chunk - j * x.msg.length)) = true from
        decide_eq_true (by rw [tm, toNat_ofNat_lt (by omega)]; exact h), ite_eq_left rfl]
    · rw [show (BitVec.ofNat 64 x.msg.length).ult (BitVec.ofNat 64 (x.chunk - j * x.msg.length)) = false from
        decide_eq_false (by rw [tm, toNat_ofNat_lt (by omega)]; exact h), ite_eq_right (by decide),
        show x.chunk - j * x.msg.length = x.msg.length by omega]
  have hlong : cLongM.eval E = false := by
    show ((!(low .W64 (turnM.eval E)).ult (low .W64 (E.load 0 40 8))) &&
      !(low .W64 (turnM.eval E) == low .W64 (E.load 0 40 8))) = false
    rw [hturn, l40, beq_self_eq_true]
    simp
  obtain ⟨ok, hrg⟩ := wK_ok
  have hdE : E.df = st.data.df := by rw [hE]; rfl
  have hrun : Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => Match E wK.S1 s.data ∧
      s.pc = Kraken.label! "memcpy" ∧ retOf s.data = Host.addrOf (k + 169)) st := by
    subst hE
    refine go C.at_.code wK_run hwf ⟨trivial, rfl, trivial⟩ (fun p hp q hq => ?_) (fun r p hp hr q hq => ?_) A.pc hm
      ⟨?_, ?_, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact rd_wr (jWr_stk (C.frame_stk hq))
      · exact .inl (.inr ⟨"memcpy", by decide, hq⟩)
    · rcases r with _ | _ | r
      · cases hp
        exact jWr_stk (C.frame_stk hq)
      · exact absurd (by simp) hr
      · simp at hp
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hlong.symm.trans h1) (by decide)
    · rintro s ⟨hm', -, hpc'⟩
      refine .done _ ⟨hm', hpc'.1.trans ?_, hpc'.2⟩
      show Int64.ofBitVec (Env.load _ 1 0 8) = _
      rw [l3]
      exact Int64.ofBitVec_toBitVec _
  refine (toRun hrun).bindR fun s1 ⟨hm1, hpc1, hret⟩ => ?_
  obtain ⟨u1, u2, -, u4⟩ := slots_leaf hm1 hwf hb0 ok
  rw [hE0] at u1 u2 u4
  have hsp : rspOf s1.data = fr m0 0 := by
    refine (regs_get hm1 hrg List.mem_cons_self).trans ?_
    rw [hE]
    exact (ofInt_zero _).symm
  have C1 := C.move u1 (u2.mono fun q hq => jWr_stk (C.frame_stk hq))
  have hdi : reg s1.data .rdi = line.1 + BitVec.ofNat 64 (8 * (j * x.msg.length)) :=
    (regs_get hm1 hrg (r := .rdi) (v := .reg .r13) (by simp)).trans ((hr _).trans A.r13)
  have hsi : reg s1.data .rsi = x.mp := (regs_get hm1 hrg (r := .rsi) (v := .load 0 88 8) (by simp)).trans l88
  have hdx : (reg s1.data .rdx).toNat = 8 * x.msg.length := by
    rw [show reg s1.data .rdx = BitVec.ofNat 64 (8 * x.msg.length) from by
      refine (regs_get hm1 hrg (r := .rdx) (v := .bin .mul .W64 turnM (.lit 8)) (by simp)).trans ?_
      show BinOp.apply .mul .W64 (turnM.eval E) (BitVec.ofNat 64 8) = _
      rw [hturn, ProverX64V3Clmul.Trace.mul_apply, Nat.mul_comm]]
    exact toNat_ofNat_lt (by omega)
  -- the replica in the lines
  have tl : (line.1 + BitVec.ofNat 64 (8 * (j * x.msg.length))).toNat = line.1.toNat + 8 * (j * x.msg.length) :=
    toNat_add_ofNat _ _ (by omega)
  have dw : ∀ q, InRange (line.1 + BitVec.ofNat 64 (8 * (j * x.msg.length))) (8 * x.msg.length) q →
      InWords (γ.tok c.worker) q := fun q hq => lines_words ht (by
    have h8 : (q - (line.1 + BitVec.ofNat 64 (8 * (j * x.msg.length)))).toNat < 8 * x.msg.length := hq
    rw [← BarFix.at_off (line.1 + BitVec.ofNat 64 (8 * (j * x.msg.length))) q, ProverAsm.Runtime.add_ofNat_add]
    refine ProverAsm.Runtime.inRange_ofLt ?_
    unfold lineBytes
    omega)
  have hmr : (x.mp, 8 * x.msg.length) ∈ x.rs := by simp [MsgArgs.rs]
  have hms : ∀ q, InRange x.mp (8 * x.msg.length) q → ¬ scratchRet m0 D.S q ∧ ¬ InWords (γ.tok c.worker) q := fun q hq =>
    ⟨(C.region hmr).2 q hq, fun h => (C.at_.use (.inl ⟨_, hmr, hq⟩)).2.2.1 (C.glob.hands C.co h)⟩
  have hstkS : ∀ q, scratchRet s1.data D.rt.budget q →
      InRange (fr m0 0 - BitVec.ofNat 64 D.rt.budget) (D.rt.budget + 8) q := fun q hq => by
    unfold scratchRet at hq
    rwa [hsp] at hq
  have hstk : ∀ q, scratchRet s1.data D.rt.budget q → scratchRet m0 D.S q := fun q hq => fr_low h0 hroom (hstkS q hq)
  have hsok : StackOk s1.data D.rt.budget := by
    have h1 := h0.1
    have h2 := h0.2.1
    have e0 := fr_toNat h0 (by omega) (o := 0) (by decide)
    refine ⟨by rw [hsp, e0]; omega, by rw [hsp, e0]; omega, fun i hi => C1.stk_map (fr_low h0 hroom ?_)⟩
    rw [hsp]
    exact ProverAsm.Runtime.inRange_ofLt hi
  have hpos : 0 < 8 * x.msg.length := by omega
  have smp : Mapped s1.data.dmem x.mp (8 * x.msg.length) := (C1.region hmr).1.1
  have snw : NoWrap x.mp (8 * x.msg.length) := (C1.region hmr).1.2
  have hpre : MemcpyPre s1.data ∧ StackOk s1.data D.rt.budget ∧ CallRule s1.data ∧
      (∀ p, InRange (reg s1.data .rsi) (reg s1.data .rdx).toNat p ∨ scratchRet s1.data D.rt.budget p →
        Rd0 D x c m0 γ p) ∧
      ∀ p, InRange (reg s1.data .rdi) (reg s1.data .rdx).toNat p ∨ scratchRet s1.data D.rt.budget p →
        Wr0 D c m0 γ p := by
    refine ⟨⟨ProverX64V3Clmul.Runtime.StackOk.mono hsok (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩, hsok,
      .of_sub C.pre.align (hsp.trans (fr_zero m0)) (by decide) (hm1.df.trans (hdE.trans A.df)), fun p hp => ?_,
      fun p hp => ?_⟩
    · show Mapped s1.data.dmem (reg s1.data .rdi) (reg s1.data .rdx).toNat
      rw [hdi, hdx]
      exact fun t htt => u1 _ (C.facts (jWr_tok (dw _ (ProverAsm.Runtime.inRange_ofLt htt)))).2.1
    · show Mapped s1.data.dmem (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [hsi, hdx]
      exact smp
    · show NoWrap (reg s1.data .rdi) (reg s1.data .rdx).toNat
      rw [hdi, hdx]
      unfold NoWrap
      rw [tl]
      omega
    · show NoWrap (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [hsi, hdx]
      exact snw
    · show Apart (reg s1.data .rdi) (reg s1.data .rdx).toNat (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [hdi, hsi, hdx]
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange hpos hpos fun t htt h' =>
        (hms _ (ProverAsm.Runtime.inRange_ofLt htt)).2 (dw _ h')
    · show Apart (reg s1.data .rdi) (reg s1.data .rdx).toNat (rspOf s1.data) 8
      rw [hdi, hdx, hsp]
      refine ProverX64V3Clmul.Trace.apart_of_not_inRange hpos (by decide) fun t htt h' => C.tok_stk (dw _ h') ?_
      rw [fr_add]
      exact C.fr_stk (by omega)
    · rcases hp with hp | hp
      · rw [hsi, hdx] at hp
        exact rd_region hmr hp
      · exact rd_wr (jWr_stk (hstk p hp))
    · rcases hp with hp | hp
      · rw [hdi, hdx] at hp
        exact jWr_tok (dw p hp)
      · exact jWr_stk (hstk p hp)
  have hcall := X64.memcpyR_claim (Rd := Rd0 D x c m0 γ) (Wr := Wr0 D c m0 γ) (Nat.le_refl D.rt.budget) s1.data hpre
  have es : (⟨s1.data, Kraken.label! "memcpy"⟩ : MachineState) = s1 := by
    show _ = (⟨s1.data, s1.pc⟩ : MachineState)
    rw [hpc1]
  rw [es] at hcall
  refine Eventually.monoR hcall fun s2 h => ?_
  obtain ⟨hpc2, hsp2, hU, hdf2⟩ := h
  obtain ⟨hcp, hso, hk2, hsv⟩ := ProverAsm.Witness.X64.Tramp.Copied.of_memcpy hU (by rw [hsi, hdx]; exact smp) (by
    rw [hdi, hdx]
    exact fun t htt h' => C.tok_stk (dw _ (ProverAsm.Runtime.inRange_ofLt htt)) (hstk _ (BarFix.toRet h')))
  rw [hdi, hsi, hdx] at hcp
  rw [hdi, hdx] at hso
  have hall : SameOutside st.data.dmem s2.data.dmem fun q =>
      InRange (line.1 + BitVec.ofNat 64 (8 * (j * x.msg.length))) (8 * x.msg.length) q ∨ scratchRet m0 D.S q :=
    fun q hq => (hso q fun h' => hq (h'.imp_right fun h' => hstk q (BarFix.toRet h'))).trans
      (u2 q fun h' => hq (.inr (C.frame_stk h')))
  have hkall : Kept st.data.dmem s2.data.dmem := fun q hq => hk2 q (u1 q hq)
  -- the frame
  have hfr : ∀ o, 8 ≤ o → o < 248 → s2.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o h8 ho => by
    have e := u4 o ho (by omega) fun w hw => absurd hw List.not_mem_nil
    rw [fr_add, Nat.zero_add] at e
    refine (hso _ fun h' => ?_).trans e
    rcases h' with h' | h'
    · exact C.tok_stk (dw _ h') (C.fr_stk ho)
    · exact fr_off_low h0 hroom h8 ho (hstkS _ (BarFix.toRet h'))
  have hreg : ∀ g, calleeSaved g = true → (g, Sym.reg g) ∈ [(Reg64.rsp, Sym.ptr 0 0), (.rbx, turnM), (.rdi, .reg .r13),
      (.rsi, .load 0 88 8), (.rdx, .bin .mul .W64 turnM (.lit 8)), (.rbp, .reg .rbp), (.r13, .reg .r13),
      (.r14, .reg .r14), (.r15, .reg .r15)] → reg s2.data g = reg st.data g := fun g h1 h2 =>
    (hsv g h1).trans ((regs_get hm1 hrg h2).trans (hr g))
  obtain ⟨len, s1', s2'⟩ := A.loop.scr
  refine ⟨hkall, fun q hq => hall q fun h => hq (h.elim (fun h => jWr_tok (dw q h)) jWr_stk), hpc2.trans hret,
    hsp2.trans (by rw [hsp]; exact fr_add m0 0 8), hdf2,
    (hsv .rbx rfl).trans ((regs_get hm1 hrg (r := .rbx) (v := turnM) (by simp)).trans hturn),
    (hreg .r13 rfl (by simp)).trans A.r13, (hreg .rbp rfl (by simp)).trans A.rbp, (hreg .r14 rfl (by simp)).trans A.r14,
    (hreg .r15 rfl (by simp)).trans A.r15, A.task.of_agree fun t htt => ?_,
    ⟨A.loop.frame.move (fun _ hw => bodyW_at hw) fun o h1 h2 => hfr o (by omega) h2,
      (hfr 15 (by decide) (by decide)).trans A.loop.flag, ⟨len, scratchF_congr s1' (fun q hq => hall q fun h =>
        h.elim (fun h => C.tok_cell (dw q h) hq) (C.cell_stk hq)) fun a ha => hkall _ (f3 a ha), s2'⟩, A.loop.tok⟩,
    fun j' hj' => ?_⟩
  · rw [fr_add]
    exact hfr _ (by omega) (by omega)
  · by_cases e : j' = j
    · -- the replica copied
      subst e
      have h := C1.msg_at
      refine ⟨by unfold NoWrap; rw [tl]; omega, fun t htt => (hcp t ?_).trans (h.2 t htt)⟩
      rwa [ProverAsm.Contract.Commit.length_flatMap_toBytes] at htt
    · -- a replica behind
      have hlt : j' < j := by omega
      have hle : j' * x.msg.length + x.msg.length ≤ j * x.msg.length := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ hlt
      refine ProverX64V3Clmul.Ntt.HandOver.ksAt_of_agree (A.rows j' hlt) fun t htt => hall _ fun h => ?_
      have tj : (line.1 + BitVec.ofNat 64 (8 * (j' * x.msg.length)) + BitVec.ofNat 64 t).toNat =
          line.1.toNat + 8 * (j' * x.msg.length) + t := by
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      rcases h with h | h
      · rw [NativeRustcX64.Sym.inRange_iff (by rw [tl]; omega), tl, tj] at h
        omega
      · refine C.tok_stk (lines_words ht ?_) h
        rw [ProverAsm.Runtime.add_ofNat_add]
        refine ProverAsm.Runtime.inRange_ofLt ?_
        unfold lineBytes
        omega

/-- **A turn of the copy.** -/
theorem copy_turn (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (ht : γ.tok c.worker = lineTok line)
    (hj : j < x.reps) (A : AtCopy k D x c m0 i tk line j st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧ ((j + 1 < x.reps ∧ AtCopy k D x c m0 i tk line (j + 1) s) ∨
        AtSrc k D x c m0 i tk line s)) st := by
  refine (copy_call C ht hj A).bindR fun s1 ⟨v1, v2, B⟩ => ?_
  have C1 := C.move v1 v2
  have hsh := C.at_.shape
  have hcp := hsh.chunk_le
  have hmp := hsh.len_pos
  have hrep := hsh.rep_le hj
  have hce := hsh.chunk_reps
  have hwf : (wenv s1.data [(fr m0 0, 248)] [0] (fun _ => 0) 0).WFRo :=
    wenv_wf1 (rs := []) (fun p hp => by rw [List.mem_singleton] at hp; rw [hp]; exact C1.frame_reg)
      (fun r h1 h2 => absurd h2 (by simp only [List.length_nil]; omega)) fun p hp => absurd hp List.not_mem_nil
  have hm : Match (wenv s1.data [(fr m0 0, 248)] [0] (fun _ => 0) 0) sM s1.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨B.rsp.trans (fr_add m0 0 8).symm, trivial⟩ trivial trivial trivial
  have tm : (BitVec.ofNat 64 x.msg.length).toNat = x.msg.length := toNat_ofNat_lt (by omega)
  have hmore : cMoreM.eval (wenv s1.data [(fr m0 0, 248)] [0] (fun _ => 0) 0) = !decide (x.chunk - j * x.msg.length =
      x.msg.length) := by
    show (!(low .W64 (reg s1.data .rbp) == low .W64 (reg s1.data .rbx))) = _
    rw [low_W64, low_W64, B.rbp, B.rbx]
    refine congrArg _ ?_
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    have := congrArg BitVec.toNat e
    rwa [tm, toNat_ofNat_lt (by omega)] at this
  have hsucc : (j + 1) * x.msg.length = j * x.msg.length + x.msg.length := Nat.succ_mul _ _
  have fl : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ bodyW x m0 (cellOf D c) line.1 →
      (wenv s1.data [(fr m0 0, 248)] [0] (fun _ => 0) 0).load 0 o 8 = v := fun h => B.loop.frame.load rfl h
  have l32 : (wenv s1.data [(fr m0 0, 248)] [0] (fun _ => 0) 0).load 0 32 8 = BitVec.ofNat 64 i := load_addr (by
    show WordAt s1.data.dmem (fr m0 0 + BitVec.ofNat 64 32) 8 _
    rw [fr_add]
    exact B.task)
  obtain ⟨⟨m1, r1⟩, m2, r2⟩ := wM_ok
  refine toRun (go C.at_.code wM_run hwf ⟨trivial, trivial, trivial⟩ (fun p hp q hq => ?_) (fun r p hp hr q hq => ?_)
    B.pc hm ⟨?_, ?_, trivial⟩)
  · rw [List.mem_singleton] at hp
    subst hp
    exact rd_wr (jWr_stk (C.frame_stk hq))
  · have := (List.getElem?_eq_some_iff.mp hp).1
    simp only [List.length_cons, List.length_nil] at this
    exact absurd (List.mem_singleton.mpr (by omega)) hr
  · rintro s ⟨hm', ⟨h1, -⟩, hpc'⟩
    have hd : ∀ q, s.data.dmem.get? q = s1.data.dmem.get? q := same_leaf hm' hwf m1
    have h1 := hmore.symm.trans h1
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    have hj1 : j + 1 < x.reps := Classical.byContradiction fun h => h1 (by
      rw [hce, show x.reps = j + 1 by omega, hsucc]
      omega)
    have hk : Kept s1.data.dmem s.data.dmem := fun q hq => by rw [hd]; exact hq
    refine .done _ ⟨fun q hq => hk q (v1 q hq), fun q hq => (hd q).trans (v2 q hq), .inl ⟨hj1, hpc',
      (regs_get hm' r1 List.mem_cons_self).trans (fr_add m0 0 8), hm'.df.trans B.df,
      (regs_get hm' r1 (r := .r13) (v := .bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .rbx) (.lit 8))) (by simp)).trans
        ?_, (regs_get hm' r1 (r := .rbp) (v := .bin .sub .W64 (.reg .rbp) (.reg .rbx)) (by simp)).trans ?_,
      (regs_get hm' r1 (r := .r14) (v := .reg .r14) (by simp)).trans B.r14,
      (regs_get hm' r1 (r := .r15) (v := .reg .r15) (by simp)).trans B.r15, B.task.of_agree fun t _ => hd _,
      B.loop.move (fun o _ _ => hd _) fun q _ => hd q,
      fun j' hj' => ProverX64V3Clmul.Ntt.HandOver.ksAt_of_agree (B.rows j' hj') fun t _ => hd _⟩⟩
    · show BinOp.apply .add .W64 (reg s1.data .r13) (BinOp.apply .mul .W64 (reg s1.data .rbx) (BitVec.ofNat 64 8)) = _
      rw [B.r13, B.rbx, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply, ProverAsm.Runtime.add_ofNat_add,
        hsucc, Nat.mul_add, Nat.mul_comm x.msg.length 8]
    · show BinOp.apply .sub .W64 (reg s1.data .rbp) (reg s1.data .rbx) = _
      rw [B.rbp, B.rbx, ProverX64V3Clmul.Ntt.HandOver.sub_ofNat (by omega) (by omega), hsucc, Nat.sub_sub]
  · rintro s ⟨hm', ⟨h1, -⟩, hpc'⟩
    have hd : ∀ q, s.data.dmem.get? q = s1.data.dmem.get? q := same_leaf hm' hwf m2
    have h1 := hmore.symm.trans h1
    rw [Bool.not_eq_false', decide_eq_true_iff] at h1
    have hj1 : x.reps = j + 1 := by
      refine Nat.eq_of_mul_eq_mul_right hmp ?_
      rw [← hce, hsucc]
      omega
    have hk : Kept s1.data.dmem s.data.dmem := fun q hq => by rw [hd]; exact hq
    refine .done _ ⟨fun q hq => hk q (v1 q hq), fun q hq => (hd q).trans (v2 q hq), .inr ⟨hpc',
      (regs_get hm' r2 List.mem_cons_self).trans (fr_add m0 0 8), hm'.df.trans B.df,
      (regs_get hm' r2 (r := .rbx) (v := .load 0 32 8) (by simp)).trans l32,
      (regs_get hm' r2 (r := .r15) (v := .reg .r15) (by simp)).trans B.r15,
      ⟨(regs_get hm' r2 (r := .rbp) (v := .load 0 104 8) (by simp)).trans (fl (by simp [bodyW])),
        (regs_get hm' r2 (r := .r13) (v := .load 0 48 8) (by simp)).trans (fl (by simp [bodyW, headW]))⟩,
      B.loop.move (fun o _ _ => hd _) fun q _ => hd q,
      .inr ⟨regs_get hm' r2 (r := .rcx) (v := .lit 0) (by simp), fun j' hj' =>
        ProverX64V3Clmul.Ntt.HandOver.ksAt_of_agree (B.rows j' (by omega)) fun t _ => hd _⟩⟩⟩

/-- **The copy of the replicas that are left.** -/
theorem copies_run (ht : γ.tok c.worker = lineTok line) : ∀ (n j : Nat) (st : MachineState), x.reps - j = n → j < x.reps →
    Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem → AtCopy k D x c m0 i tk line j st →
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧ AtSrc k D x c m0 i tk line s) st
  | 0, j, _, hn, hj, _, _ => absurd hn (by omega)
  | n + 1, j, st, hn, hj, C, A => (copy_turn C ht hj A).bindR fun s1 ⟨v1, v2, h⟩ => by
    rcases h with ⟨hj1, B⟩ | B
    · exact (copies_run ht n (j + 1) s1 (by omega) hj1 (C.move v1 v2) B).monoR fun s ⟨w1, w2, w3⟩ =>
        ⟨fun q hq => w1 q (v1 q hq), fun q hq => (w2 q hq).trans (v2 q hq), w3⟩
    · exact .done _ ⟨v1, v2, B⟩

/-- **From the head to the source of task `i`.** -/
theorem src_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (ht : γ.tok c.worker = lineTok line)
    (hi : i < c.stop) (H : AtHead k D x c m0 i tk line st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧ AtSrc k D x c m0 i tk line s) st := by
  refine (toRun (head_run C hi H)).bindR fun s1 ⟨v1, v2, h⟩ => ?_
  rcases h with h | h
  · exact .done _ ⟨v1, v2, h⟩
  · exact (copies_run ht x.reps 0 s1 rfl x.reps_pos (C.move v1 v2) h).monoR fun s ⟨w1, w2, w3⟩ =>
      ⟨fun q hq => w1 q (v1 q hq), fun q hq => (w2 q hq).trans (v2 q hq), w3⟩

end

end

#guard_axioms copy_call
#guard_axioms src_run

end ProverX64V3Clmul.Ntt.DeepMsg
