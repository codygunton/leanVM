module

public import ProverX64V3Clmul.Ntt.GatheredRun.ReplHead
import all ProverX64V3Clmul.Ntt.GatheredRun.ReplWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.SrcOutWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.SrcWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for replicas: the call of `run_layers`

- `repl_layers`: from 262 to the call, on the scratch and with no source (`AtLayersR`). The code writes the call's
  arguments below the frame, and the block in the frame.
- `repl_back`: from the call's return (281) to the copy with `memcpy` (305), or past the division of the streamed copy
  (299 or 347).
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc

set_option Elab.async false

@[expose] public section

/-- **At the call of `run_layers`** for the block `bl`, from the state `st`: on the scratch, with no source. -/
structure AtLayersR [Host] (X : SrcCx .replicas) (k bl : Nat) (st s : MachineState) : Prop
    extends AtCallW k 281 X.y X.m0 X.scr 0#64 (2 ^ X.y.gp.g * X.y.gp.numNtts) bl s where
  r13 : reg s.data .r13 = reg st.data .r13
  r14 : reg s.data .r14 = reg st.data .r14
  r15 : reg s.data .r15 = X.y.pass
  rbx : reg s.data .rbx = reg st.data .rbx
  kept : Kept st.data.dmem s.data.dmem
  same : SameOutside st.data.dmem s.data.dmem fun q => InRange (fr X.m0 0 - 48#64) 48 q ∨ InRange (fr X.m0 112) 8 q
  cur : WordAt s.data.dmem (fr X.m0 112) 8 bl

/-- **What the code after the call keeps**: the registers at the copies. `I` is the rows' stride in words. -/
structure AfterR (m0 : MachineData) (d d' : MachineData) (I : Nat) : Prop where
  rsp : reg d' .rsp = fr m0 8
  r13 : reg d' .r13 = reg d .r13
  r14 : reg d' .r14 = BitVec.ofNat 64 I
  r15 : reg d' .r15 = reg d .r15
  df : d'.df = false
  mem : ∀ q, d'.dmem.get? q = d.dmem.get? q

end

public section

variable [Host] {X : SrcCx .replicas} {N0 k t bl : Nat} {st : MachineState}

/-- **From the gathered rows to the call.** -/
theorem repl_layers (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : SrcOk X N0)
    (hbl : bl + 1 < 2 ^ 64) (B : AtCallR X k t bl st) : X.Run (AtLayersR X k bl st) st := by
  obtain ⟨S, hw, hs, hr⟩ := wRCall_run
  obtain ⟨gs, gw, gm⟩ := slots_get hs
  simp only [callRegsR, regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hr
  have A := B.at'
  obtain ⟨h0, h560⟩ := A.mem.stack T
  have E := A.mem.reads T
  have hwf := envOW_wf (ro := [1]) (ret := (Host.addrOf (k + 281)).toBitVec) List.mem_cons_self h0 h560
    (fun q hq => A.mem.stk_map hq) E
  obtain ⟨hR, hW⟩ := envOW_acc (ro := [1]) (ret := (Host.addrOf (k + 281)).toBitVec) (Wr := X.Wr) List.mem_cons_self h0
    h560 E (fun q hq => (SrcCx.stk_acc hq).1) fun q hq => (SrcCx.stk_acc hq).2
  have hb0 : (envOW X.y X.m0 st.data [1] (Host.addrOf (k + 281)).toBitVec).regions[0]? =
    some (fr X.m0 0 - 48#64, 568) := rfl
  have w : ∀ {i o v : Nat}, (ProverAsm.Contract.Commit.TransformJobs.gpassWords X.y.gp X.y.src X.y.stream)[i]? =
      some (o, v) → (envOW X.y X.m0 st.data [1] (Host.addrOf (k + 281)).toBitVec).load 1 o 8 = BitVec.ofNat 64 v ∧
        v < 2 ^ 64 := fun hi =>
    ⟨ProverX64V3Clmul.Trace.eval_load (A.mem.pword _ _ _ hi), ProverX64V3Clmul.Trace.lt_of_wordAt
      (A.mem.pword _ _ _ hi)⟩
  have wL := w (i := 4) (o := 80) (v := X.y.gp.layer) rfl
  have wg := w (i := 5) (o := 88) (v := X.y.gp.g) rfl
  have ww := w (i := 12) (o := 144) (v := X.y.gp.numNtts) rfl
  have word : ∀ (o : Nat) (v : BitVec 64), (o, v) ∈ winWords X.y X.m0 (cellOf X.D X.c) X.line →
      (envOW X.y X.m0 st.data [1] (Host.addrOf (k + 281)).toBitVec).load 0 (48 + o) 8 = v := fun o v h =>
    (envOW_load (A.loop.words (o, v) h)).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  have hblk : blkR.eval (envOW X.y X.m0 st.data [1] (Host.addrOf (k + 281)).toBitVec) = BitVec.ofNat 64 bl := by
    show BinOp.apply .sub .W64 ((envOW X.y X.m0 st.data [1] (Host.addrOf (k + 281)).toBitVec).load 0 (48 + 112) 8)
      (BitVec.ofNat 64 1) = _
    rw [envOW_load B.words.cur]
    exact ProverX64V3Clmul.Ntt.GatheredRun.sub_ofNat (Nat.le_add_left 1 bl)
  have hm0 : Match (envOW X.y X.m0 st.data [1] (Host.addrOf (k + 281)).toBitVec) sOther st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show reg st.data .rsp = fr X.m0 0 - 48#64 + BitVec.ofInt 64 56
      rw [show reg st.data .rsp = _ from A.rsp]
      exact (dn_add X.m0 8).symm
    · show reg st.data .r15 = X.y.pass + BitVec.ofInt 64 0
      rw [B.r15, ProverX64V3Clmul.Trace.add_ofInt_zero]
  refine toRun (walk_thenAcc hk hw hwf ⟨rfl, trivial⟩ hR hW B.pc hm0 ⟨fun s ⟨hm, _, hp⟩ => .done _ ?_, trivial⟩)
  -- a word that the code writes
  have arg : ∀ {o v : Nat} {e : Sym}, (o, e) ∈ callSlotsR → o + 8 ≤ 568 →
      e.eval (envOW X.y X.m0 st.data [1] (Host.addrOf (k + 281)).toBitVec) = BitVec.ofNat 64 v → v < 2 ^ 64 →
      WordAt s.data.dmem (fr X.m0 0 - 48#64 + BitVec.ofNat 64 o) 8 v := fun {o v e} hi ho he hv => by
    have h := wrote_word hm hb0 ho (gs (o, e) hi) he
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at h
  refine ⟨⟨hp.1, hp.2, (hm.regs .rsp _ g1).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _), hm.df.trans A.df,
    (hm.regs .rdi _ g6).trans (word 168 X.y.ntt (by simp [winWords, keptWords])),
    (hm.regs .rsi _ g7).trans (word 72 X.scr (by simp [winWords, SrcCx.scr])),
    (hm.regs .rdx _ g8).trans (word 104 (BitVec.ofNat 64 X.y.scrLen) (by simp [winWords])), hm.regs .rcx _ g9,
    (hm.regs .r9 _ g10).trans (add_ev (a := .load 1 80 8) (b := .load 1 88 8) wL.1 wg.1), fun u hu => ?_⟩,
    hm.regs .r13 _ g5, hm.regs .r14 _ g4, (hm.regs .r15 _ g2).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _),
    hm.regs .rbx _ g3, hm.kept_ro hwf, fun q hq => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact arg (o := 8) (e := .load 1 144 8) (by simp [callSlotsR]) (by decide) ww.1 ww.2
    · exact arg (o := 16) (e := .load 1 80 8) (by simp [callSlotsR]) (by decide) wL.1 wL.2
    · exact arg (o := 24) (e := .load 1 80 8) (by simp [callSlotsR]) (by decide) wL.1 wL.2
    · exact arg (o := 32) (e := blkR) (by simp [callSlotsR]) (by decide) hblk (by omega)
    · exact arg (o := 40) (e := .lit 0) (by simp [callSlotsR]) (by decide) rfl (by decide)
  · by_cases hin : InRange (fr X.m0 0 - 48#64) 568 q
    · rw [← BarFix.at_off (fr X.m0 0 - 48#64) q] at hq ⊢
      refine keep_byte hm hb0 gm hin fun ab hab h' => hq ?_
      simp only [callSlotsR, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hab
      by_cases h48 : (q - (fr X.m0 0 - 48#64)).toNat < 48
      · exact .inl (ProverAsm.Runtime.inRange_ofLt h48)
      · obtain ⟨j, hj, e⟩ : ∃ j < 8, (q - (fr X.m0 0 - 48#64)).toNat = 160 + j := by
          refine ⟨(q - (fr X.m0 0 - 48#64)).toNat - 160, ?_, ?_⟩ <;>
            rcases hab with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at h' <;> omega
        refine .inr ?_
        rw [e, BitVec.ofNat_add, ← BitVec.add_assoc, ← dn_add X.m0 112]
        exact ProverAsm.Runtime.inRange_ofLt hj
    · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gw fun r hr x n hb hin' => ?_
      obtain rfl := List.mem_singleton.mp hr
      rw [hb0] at hb
      cases hb
      exact hin hin'
  · have h := arg (o := 160) (e := blkR) (by simp [callSlotsR]) (by decide) hblk (by omega)
    rwa [show fr X.m0 0 - 48#64 + BitVec.ofNat 64 160 = fr X.m0 112 from dn_add X.m0 112] at h

/-- The test of the stream byte after the call. -/
theorem repl_plain (hstrm : st.data.dmem.get? (fr X.m0 23) = some (if X.y.stream then 1 else 0)) :
    cPlainW.eval (envOW X.y X.m0 st.data [0, 1] 0#64) = !X.y.stream := by
  have vs : (envOW X.y X.m0 st.data [0, 1] 0#64).load 0 (48 + 23) 1 =
      BitVec.ofNat 64 (if X.y.stream then 1 else 0) := by
    refine ProverX64V3Clmul.Trace.eval_load (wordAt_of_digits (by split <;> decide) fun j hj => ?_)
    obtain rfl : j = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    show st.data.dmem.get? (fr X.m0 0 - 48#64 + BitVec.ofNat 64 (48 + 23)) = _
    rw [dn_add, hstrm]
    cases X.y.stream <;> rfl
  show (low .W8 ((envOW X.y X.m0 st.data [0, 1] 0#64).load 0 (48 + 23) 1) == low .W8 (BitVec.ofNat 64 0)) = _
  rw [vs]
  cases X.y.stream <;> decide

/-- The values after the call, for a window with the stream byte: `R` rows of `L` lines. -/
theorem repl_vals {n L R : Nat} (hn : WordAt st.data.dmem (X.y.pass + BitVec.ofNat 64 144) 8 n)
    (a1 : WordAt st.data.dmem (fr X.m0 192) 8 0) (a2 : WordAt st.data.dmem (fr X.m0 184) 8 (L * R)) (a3 : n = 8 * L)
    (a5 : 0 < R) (a6 : L * R < 2 ^ 61) : (cOffW 240).eval (envOW X.y X.m0 st.data [0, 1] 0#64) = false ∧
      linesW.eval (envOW X.y X.m0 st.data [0, 1] 0#64) = BitVec.ofNat 64 L ∧
      (envOW X.y X.m0 st.data [0, 1] 0#64).load 0 232 8 = BitVec.ofNat 64 (L * R) ∧ L < 2 ^ 61 := by
  have hn64 := ProverX64V3Clmul.Trace.lt_of_wordAt hn
  have v2 : (envOW X.y X.m0 st.data [0, 1] 0#64).load 0 (48 + 184) 8 = BitVec.ofNat 64 (L * R) := envOW_load a2
  refine ⟨?_, ?_, v2, Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right L a5) a6⟩
  · show (!(low .W64 ((envOW X.y X.m0 st.data [0, 1] 0#64).load 0 (48 + 192) 8) ==
      low .W64 (BitVec.ofNat 64 0))) = false
    rw [envOW_load (o := 192) a1]
    decide
  · have hv : (Sym.load 1 144 8).eval (envOW X.y X.m0 st.data [0, 1] 0#64) = BitVec.ofNat 64 n :=
      ProverX64V3Clmul.Trace.eval_load hn
    refine (shr3_eval hv hn64).trans ?_
    rw [a3, Nat.mul_div_cancel_left L (by decide)]

omit [Host] in
/-- A row with a line passes the test for it. -/
theorem cNoLines_eval [Kraken.Labels] {env : Env} {L : Nat} (h : linesW.eval env = BitVec.ofNat 64 L) (h0 : 0 < L)
    (hL : L < 2 ^ 61) : cNoLinesW.eval env = false := by
  refine Bool.eq_false_iff.mpr fun h' => ?_
  have h' : (low .W64 (linesW.eval env) == low .W64 (BitVec.ofNat 64 0)) = true := h'
  rw [h, low_W64, low_W64, beq_iff_eq] at h'
  have h1 := congrArg BitVec.toNat h'
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
  omega

/-- What a leaf after the call has. -/
theorem AfterR.of {n I : Nat} {S' : SState} {s : MachineState} (T : SrcOk X N0) (H : SrcIn X st.data.dmem)
    (h14 : reg st.data .r14 = BitVec.ofNat 64 n) (hbx : reg st.data .rbx = BitVec.ofNat 64 I)
    (h15 : reg st.data .r15 = X.y.pass) (hdf : st.data.df = false)
    (hm : Match (envOW X.y X.m0 st.data [0, 1] 0#64) S' s.data) (hz : S'.mem = [])
    (g1 : S'.reg .rsp = some (.ptr 0 56)) (g2 : S'.reg .r14 = some (.bin .mul .W64 (.reg .r14) (.reg .rbx)))
    (g3 : S'.reg .r13 = some (.reg .r13)) (g4 : S'.reg .r15 = some (.ptr 1 0)) :
    AfterR X.m0 st.data s.data (n * I) := by
  obtain ⟨h0, h560⟩ := H.stack T
  have hwf := envOW_wf (ro := [0, 1]) (ret := 0#64) (List.mem_cons_of_mem _ List.mem_cons_self) h0 h560
    (fun q hq => H.stk_map hq) (H.reads T)
  exact ⟨(hm.regs .rsp _ g1).trans (dn_add X.m0 8), hm.regs .r13 _ g3,
    (hm.regs .r14 _ g2).trans (mul_ev (a := .reg .r14) (b := .reg .rbx) h14 hbx),
    ((hm.regs .r15 _ g4).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _)).trans h15.symm, hm.df.trans hdf,
    fun q => congrArg (fun d : DataMem => d.get? q) (hm.dmem_eq_ro hwf hz)⟩

/-- **The end of the way to a copy**, from the state `st` at the return of the call. -/
@[expose] def BackR (X : SrcCx .replicas) (k n L R I : Nat) (st s : MachineState) : Prop :=
  AfterR X.m0 st.data s.data (n * I) ∧ (X.y.stream = false → s.pc = Host.addrOf (k + 305)) ∧
    (X.y.stream = true → (∃ i ∈ [298, 346], s.pc = Host.addrOf (k + (i + 1))) ∧
      reg s.data .rsi = BitVec.ofNat 64 (L * R) ∧ reg s.data .rdx = 0#64 ∧ reg s.data .rcx = BitVec.ofNat 64 L)

/-- **Past the division** of the streamed copy. -/
theorem repl_past {n L R I i : Nat} {w' : Width} {s1 : MachineState}
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hw' : w' = .W32 ∨ w' = .W64)
    (hi : i ∈ [298, 346]) (hc : ProverX64V3Clmul.Ntt.RunClosure0.code[i]? = some (divDir w' .rcx)) (hL : 0 < L)
    (h1 : L * R < 2 ^ w'.bits) (h2 : L < 2 ^ w'.bits) (hy : X.y.stream = true)
    (F : AfterR X.m0 st.data s1.data (n * I)) (hax : reg s1.data .rax = BitVec.ofNat 64 (L * R))
    (hdx : reg s1.data .rdx = 0#64) (hcx : reg s1.data .rcx = BitVec.ofNat 64 L)
    (hsi : reg s1.data .rsi = BitVec.ofNat 64 (L * R)) (hpc : s1.pc = Host.addrOf (k + i)) :
    Eventually (step1Acc X.Rd X.Wr Host.exe) (BackR X k n L R I st) s1 := by
  refine (div_reg hk hw' hc hL h1 h2 hpc hax hdx hcx).monoR fun s2 ⟨hpc2, _, hdx2, hkeep, hdf2, hd⟩ => ?_
  refine ⟨⟨(hkeep _ (by decide) (by decide)).trans F.rsp, (hkeep _ (by decide) (by decide)).trans F.r13,
    (hkeep _ (by decide) (by decide)).trans F.r14, (hkeep _ (by decide) (by decide)).trans F.r15, hdf2.trans F.df,
    fun q => (hd q).trans (F.mem q)⟩, fun h => absurd (h.symm.trans hy) Bool.false_ne_true, fun _ => ⟨⟨i, hi, hpc2⟩,
      (hkeep _ (by decide) (by decide)).trans hsi, ?_, (hkeep _ (by decide) (by decide)).trans hcx⟩⟩
  rw [hdx2, Nat.mul_mod_right]

omit [Host] in
/-- Two numbers that pass the code's test are below `2 ^ 32`. -/
theorem small_lt {x l : Nat} (hx : x < 2 ^ 61) (hl : l < 2 ^ 61) (h : (low .W64 (BinOp.apply .and .W64
    (BinOp.apply .or .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 l)) (BitVec.ofNat 64 2305843004918726656)) ==
      low .W64 (BitVec.ofNat 64 0)) = true) : x < 2 ^ 32 ∧ l < 2 ^ 32 := by
  simp only [BinOp.apply, low_W64, ext_W64] at h
  rw [beq_iff_eq] at h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show l < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2305843004918726656 < 2 ^ 64 by decide), Nat.zero_mod] at h1
  have h2 := mask_lt h1 (Nat.or_lt_two_pow hx hl)
  exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h2, Nat.lt_of_le_of_lt Nat.right_le_or h2⟩

/-- **From the return of `run_layers`**, with a row's words in R14, the step in RBX and the pass in R15.

- A window without the stream byte: to the copy with `memcpy`.
- A window with it: past the division of the group's `L * R` lines by a row's `L`. -/
theorem repl_back {n L R I : Nat} (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : SrcOk X N0)
    (H : SrcIn X st.data.dmem) (hstrm : st.data.dmem.get? (fr X.m0 23) = some (if X.y.stream then 1 else 0))
    (hn : WordAt st.data.dmem (X.y.pass + BitVec.ofNat 64 144) 8 n)
    (hal : X.y.stream = true → WordAt st.data.dmem (fr X.m0 192) 8 0 ∧
      WordAt st.data.dmem (fr X.m0 184) 8 (L * R) ∧ n = 8 * L ∧ 0 < L ∧ 0 < R ∧ L * R < 2 ^ 61)
    (hpc : st.pc = Host.addrOf (k + 281)) (hsp : rspOf st.data = fr X.m0 0 - 48#64 + 8#64)
    (h14 : reg st.data .r14 = BitVec.ofNat 64 n) (hbx : reg st.data .rbx = BitVec.ofNat 64 I)
    (h15 : reg st.data .r15 = X.y.pass) (hdf : st.data.df = false) :
    X.Run (BackR X k n L R I st) st := by
  obtain ⟨S0, S1, S2, S3, S4, hw, ⟨z0, r0⟩, ⟨z3, r3⟩, z4, r4⟩ := wRRet_run
  obtain ⟨-, -, hdv⟩ := code_divR
  simp only [retRegsR, regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at r0 r3 r4
  obtain ⟨h0, h560⟩ := H.stack T
  have E := H.reads T
  have hwf := envOW_wf (ro := [0, 1]) (ret := 0#64) (List.mem_cons_of_mem _ List.mem_cons_self) h0 h560
    (fun q hq => H.stk_map hq) E
  obtain ⟨hR, hW⟩ := envOW_acc (ro := [0, 1]) (ret := 0#64) (Wr := X.Wr) (List.mem_cons_of_mem _ List.mem_cons_self) h0
    h560 E (fun q hq => (SrcCx.stk_acc hq).1) fun q hq => (SrcCx.stk_acc hq).2
  have hm0 : Match (envOW X.y X.m0 st.data [0, 1] 0#64) sRetR st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hsp, ?_, trivial⟩ trivial trivial trivial
    show reg st.data .r15 = X.y.pass + BitVec.ofInt 64 0
    rw [h15, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have strm : ∀ {b : Bool}, cPlainW.eval (envOW X.y X.m0 st.data [0, 1] 0#64) = b → X.y.stream = !b := fun h => by
    rw [← h, repl_plain hstrm, Bool.not_not]
  have vals := fun h : X.y.stream = true =>
    let ⟨a1, a2, a3, _, a5, a6⟩ := hal h
    repl_vals hn a1 a2 a3 a5 a6
  refine toRun (walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hR hW hpc hm0
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩)
  · rintro s ⟨hm, hcs, hpc'⟩
    have hy : X.y.stream = false := strm hcs.1
    obtain ⟨g1, g2, g3, g4⟩ := r0
    exact .done _ ⟨.of T H h14 hbx h15 hdf hm z0 g1 g2 g3 g4, fun _ => hpc',
      fun h => absurd (hy.symm.trans h) Bool.false_ne_true⟩
  · rintro s ⟨-, hcs, -⟩
    exact absurd ((vals (strm hcs.2.1)).1.symm.trans hcs.1) Bool.false_ne_true
  · rintro s ⟨-, hcs, -⟩
    exact absurd ((cNoLines_eval (vals (strm hcs.2.2.1)).2.1 (hal (strm hcs.2.2.1)).2.2.2.1
      (vals (strm hcs.2.2.1)).2.2.2).symm.trans hcs.1) Bool.false_ne_true
  · rintro s ⟨hm, hcs, hpc'⟩
    have hy : X.y.stream = true := strm hcs.2.2.2.1
    obtain ⟨-, v2, v3, v4⟩ := vals hy
    obtain ⟨-, -, -, a4, -, a6⟩ := hal hy
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := r3
    have h : (low .W64 (BinOp.apply .and .W64 (BinOp.apply .or .W64 ((envOW X.y X.m0 st.data [0, 1] 0#64).load 0
      232 8) (linesW.eval (envOW X.y X.m0 st.data [0, 1] 0#64))) (BitVec.ofNat 64 2305843004918726656)) ==
        low .W64 (BitVec.ofNat 64 0)) = true := hcs.1
    rw [v3, v2] at h
    obtain ⟨l1, l2⟩ := small_lt a6 v4 h
    refine repl_past hk (.inl rfl) (by simp) hdv.2 a4 l1 l2 hy (.of T H h14 hbx h15 hdf hm z3 g5 g6 g7 g8)
      ((hm.regs .rax _ g1).trans ?_) (hm.regs .rdx _ g2) ((hm.regs .rcx _ g3).trans v2) ((hm.regs .rsi _ g4).trans v3)
      hpc'
    show UnOp.apply .trunc .W32 ((envOW X.y X.m0 st.data [0, 1] 0#64).load 0 232 8) = _
    rw [v3]
    exact ProverAsm.Commit.X64.Absorb.trunc32_apply l1
  · rintro s ⟨hm, hcs, hpc'⟩
    have hy : X.y.stream = true := strm hcs.2.2.2.1
    obtain ⟨-, v2, v3, v4⟩ := vals hy
    obtain ⟨-, -, -, a4, -, a6⟩ := hal hy
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := r4
    have p1 : L * R < 2 ^ 64 := by omega
    have p2 : L < 2 ^ 64 := by omega
    exact repl_past hk (.inr rfl) (by simp) hdv.1 a4 p1 p2 hy (.of T H h14 hbx h15 hdf hm z4 g5 g6 g7 g8)
      ((hm.regs .rax _ g1).trans v3) (hm.regs .rdx _ g2) ((hm.regs .rcx _ g3).trans v2) ((hm.regs .rsi _ g4).trans v3)
      hpc'

end

#guard_axioms repl_layers
#guard_axioms repl_back

end ProverX64V3Clmul.Ntt.GatheredRun
