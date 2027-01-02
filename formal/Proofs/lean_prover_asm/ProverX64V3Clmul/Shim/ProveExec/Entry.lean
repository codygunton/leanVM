module

import ProverX64V3Clmul.Runtime.DfRun
import ProverX64V3Clmul.Runtime.BodyStep
public import ProverX64V3Clmul.Shim.ProveExec.Ret
public import ProverAsm.Layout.X64.Frag.FrontPlaced

/-!
# The head of `cpu::prove_execution` (`0` to `69`, or the return with `Err(UnconstrainedReads)`)

`head_spec`: from the entry (`HeadPre`), with no unconstrained read, the code reaches directive 69 (`.LBB325_13`), where
the layout begins, in a state `At69`: the runtime's state is the entry's, and memory changed only in the 2936 bytes of
stack that the frame takes. With unconstrained reads it writes `Err(UnconstrainedReads)`, the reads' `Vec` moved into
it, frees the rest of the run and the lanes, and returns (`HeadErr`).

Only `free`'s contract is a premise. Each theorem holds for every runtime.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open ProverAsm.Layout.X64.Frag (FrontPlaced)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Statement.Commit
open ProverX64V3Clmul.Shim.Drop
open ProverX64V3Clmul.Shim.Drop.Trace (sl sl_in sl_len Runs Same tz tz_eval RowsOk code1 kept_of_same)
open ProverAsm.Model.End (fieldOf)

@[expose] public section

/-- **At directive 69**, from the entry `m`, the runtime as at the entry: RSP 2936 bytes below the entry's, the
arguments in RSI, RCX, R8 and R9 as at the entry, the result in R14, `0` in R15; in the frame the pushed registers, the
execution's address at `192(%rsp)` and that of its unconstrained reads at `144(%rsp)`; memory changed only in the frame,
no byte unmapped; the direction flag clear. -/
structure At69 [Kraken.Labels] (m d : MachineData) : Prop where
  rsp : rspOf d = rspOf m - BitVec.ofNat 64 hF.P
  df : d.df = false
  kept : Kept m.dmem d.dmem
  same : SameOutside m.dmem d.dmem (InRange (rspOf m - BitVec.ofNat 64 hF.P) hF.P)
  words : ∀ x ∈ hF.saved,
    KeccakF.WordAt d.dmem (stackBelow m (hF.P + 8) + BitVec.ofNat 64 x.2) (m.regs.get64 x.1)
  exec : wordOf d.dmem (rspOf d + BitVec.ofNat 64 192) 8 = (reg m .rdx).toNat
  reads : wordOf d.dmem (rspOf d + BitVec.ofNat 64 144) 8 = (off (reg m .rdx) 32).toNat
  args : ∀ r ∈ [Reg64.rsi, .rcx, .r8, .r9], d.regs.get64 r = m.regs.get64 r
  r14 : reg d .r14 = reg m .rdi
  r15 : reg d .r15 = 0

/-- **The return with `Err(UnconstrainedReads)`**: the result's tag, the reads' `Vec` (capacity, buffer, length) in its
next three words, the reads' buffer still live, and what every error exit leaves (`ErrPost`). -/
def HeadErr [Host] (rt : Runtime) (N : Nat) (σ : RtState) (a : RunMem) (F : List Blk) (m m' : MachineData) :
    Prop :=
  ∃ σ', ErrPost rt N σ σ' F m m' ∧ fieldOf m'.dmem (reg m .rdi) 0 = 2 ^ 63 + 2 ∧
    fieldOf m'.dmem (reg m .rdi) 1 = a.urCap ∧ fieldOf m'.dmem (reg m .rdi) 2 = a.urBuf.toNat ∧
    fieldOf m'.dmem (reg m .rdi) 3 = a.urLen ∧ ∀ b ∈ a.ur, b ∈ σ'.live ∧ b ∉ F

/-- The entry's environment: the frame, the execution, the result's first 32 bytes, the lanes' `Vec`. -/
abbrev eEnv [Kraken.Labels] (m : MachineData) : Env :=
  FE hF m m [(reg m .rdx, 296), (reg m .rdi, 32), (reg m .rcx, 24)] 0

end

public section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {a : RunMem} {B : BitVec 64 → Nat} {m : MachineData}

/-- A byte that a block wrote. -/
theorem byte_written {env : Env} {S' : SState} {d : MachineData} (hm : Match env S' d) {r : Nat} {b : BitVec 64}
    {sz : Nat} (hb : env.regions[r]? = some (b, sz)) {o : Nat} (hle : o + 8 ≤ sz) {v : Sym}
    (hw : ∀ i < 8, findWrite r (o + i) S'.mem = some (v, i)) {i : Nat} (hi : i < 8) :
    d.dmem.get? (b + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf (v.eval env) i) := by
  rw [hm.mem r b sz hb (o + i) (by omega)]
  unfold memByte
  rw [hw i hi]

/-- A word that a block wrote. -/
theorem word_written {env : Env} {S' : SState} {d : MachineData} (hm : Match env S' d) {r : Nat} {b : BitVec 64}
    {sz : Nat} (hb : env.regions[r]? = some (b, sz)) {o : Nat} (hle : o + 8 ≤ sz) {v : Sym}
    (hw : ∀ i < 8, findWrite r (o + i) S'.mem = some (v, i)) :
    wordOf d.dmem (b + BitVec.ofNat 64 o) 8 = (v.eval env).toNat :=
  (LibcWitness.wordAt_of_byteOf (hm.bytesAt_write hb hle hw)).2

theorem HeadPre.env_wf (h : HeadPre rt S σ a B m) : (eEnv m).WF := by
  have hk : Left σ (a.given B m.dmem (reg m .rdx)) [] m m.dmem := Left.of_kept fun _ h ↦ h
  have hp := h.run.objsApart
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hp
  have hnr := (h.run.obj (reg m .rdi, 296) (by simp)).2.1
  have hr : Within (reg m .rdi) 32 (reg m .rdi) 296 := ⟨Nat.le_refl _, Nat.add_le_add_left (by decide) _⟩
  exact wf3 ⟨h.run.frm_mapped (st := ⟨m, 0⟩) hk, h.run.frm_noWrap⟩
    (h.run.area_obj (st := ⟨m, 0⟩) hk (o := (reg m .rdx, 296)) (by simp) within_self (Nat.succ_pos _))
    (h.run.area_obj (st := ⟨m, 0⟩) hk (o := (reg m .rdi, 296)) (by simp) hr (Nat.succ_pos _))
    (h.run.area_obj (st := ⟨m, 0⟩) hk (o := (reg m .rcx, 24)) (by simp) within_self (Nat.succ_pos _))
    (hr.apart' hp.1.2) hp.1.1 (hr.apart (apart_symm hp.2.1))

/-- **Where a block of the head writes**: the frame and, on the error, the result's first 32 bytes. -/
theorem HeadPre.written (h : HeadPre rt S σ a B m) {b : Bool} {S' : SState} {d : MachineData}
    (hm : Match (eEnv m) S' d) (hw : WritesIn b S') :
    SameOutside m.dmem d.dmem fun q ↦ InRange (rspOf m - BitVec.ofNat 64 hF.P) hF.P q ∨
      (b = true ∧ InRange (reg m .rdi) 32 q) := by
  have hnr := (h.run.obj (reg m .rdi, 296) (by simp)).2.1
  unfold NoWrap at hnr
  dsimp only at hnr
  intro q hq
  refine hm.get?_mem0 h.env_wf fun ⟨w, hw', bs, sz, hb, h1, h2⟩ ↦ hq ?_
  rcases hw w hw' with ⟨hr, h8, h9⟩ | ⟨hbt, hr, h9⟩
  · have hr0 : (eEnv m).regions[0]? = some (frm hF m) := rfl
    rw [hr, hr0] at hb
    cases hb
    exact .inl (region_in h.run h8 h9 h1 h2)
  · have hr2 : (eEnv m).regions[2]? = some (reg m .rdi, 32) := rfl
    rw [hr, hr2] at hb
    cases hb
    exact .inr ⟨hbt, (Runtime.inRange_iff (by omega)).mpr ⟨by omega, by omega⟩⟩

/-- A word of the execution, as the entry's blocks read it. -/
theorem eLoad (o : Nat) : (eEnv m).load 1 o 8 = BitVec.ofNat 64 (wordOf m.dmem (off (reg m .rdx) o) 8) :=
  load_rest (r := 0) rfl

/-- **The head of `cpu::prove_execution` on a run without unconstrained reads**: directive 69. It calls no function. `hin`, `hl`: the block's 15 directives and the target's label are placed. -/
theorem head_ok_of {k : Nat} (hin : (sl pe 0 15).IsInfixAt Host.prog (k + 0)) (hl : Kraken.label! ".LCpuProveExecution_13" = Host.addrOf (k + 69)) (h : HeadPre rt S σ a B m) (hu : a.urLen = 0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 69) ∧ At69 m st.data) ⟨m, Host.addrOf k⟩ := by
  have hlp := pe_len
  have hwf := h.env_wf
  have hr0 : (eEnv m).regions[0]? = some (frm hF m) := rfl
  obtain ⟨S1, x1, hx1, ⟨rfl, ⟨hsv1, hwr1, hslE1, hslU1⟩, hrsp1, h141, h151, hsame1⟩, -⟩ := xEntry
  have hm0 : Match (eEnv m) pS m :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩
      ⟨((frame_rsp (m := m) (rest := [(reg m .rdx, 296), (reg m .rdi, 32), (reg m .rcx, 24)]) (hF.P + 8) 0).trans
        (BitVec.add_zero _)).symm, (BitVec.add_zero _).symm, (BitVec.add_zero _).symm, (BitVec.add_zero _).symm,
        trivial⟩ trivial trivial trivial
  have hlen : a.urLen < 2 ^ 64 := by rw [← h.at_.urLen]; exact LibcWitness.wordOf_lt _ _
  have l48 : (eEnv m).load 1 48 8 = BitVec.ofNat 64 a.urLen := by rw [eLoad, h.at_.urLen]
  refine hm0.df_then (exec_at (R := fun st ↦ Match (eEnv m) S1 st.data ∧ PcOk (eEnv m)
      (.cond (tz 48) ".LCpuProveExecution_13") (Host.addrOf (k + 0 + (sl pe 0 15).length)) st)
    hin hx1 hwf (fun _ h ↦ by cases h) rfl hm0 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  simp only [PcOk] at hpc1
  rw [tz_eval l48 hlen, sl_len (by omega)] at hpc1
  simp only [hu, decide_true, ↓reduceIte] at hpc1
  have ersp : rspOf st1.data = rspOf m - BitVec.ofNat 64 hF.P := (hm1.regs _ _ hrsp1).trans frm8
  have hw : ∀ o, rspOf st1.data + BitVec.ofNat 64 o = stackBelow m (hF.P + 8) + BitVec.ofNat 64 (8 + o) := fun o ↦ by
    rw [ersp, ← frm8 (F := hF), show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
  refine .done _ ⟨hpc1.trans hl, ?_⟩
  exact
    { rsp := ersp
      df := hdf1.trans h.run.df.df
      kept := hm1.kept hwf
      same := (h.written hm1 hwr1).mono fun q hq ↦ hq.elim id fun hq ↦ absurd hq.1 (by decide)
      words := fun x hx ↦ hm1.bytesAt_write hr0 (by have := h.run.ok.saved x hx; omega) (hsv1 x hx)
      exec := by
        rw [hw, word_written hm1 hr0 (o := 200) (by show 200 + 8 ≤ 2952; decide) hslE1]
        show (reg m .rdx + 0#64).toNat = _
        rw [BitVec.add_zero]
      reads := by
        rw [hw, word_written hm1 hr0 (o := 152) (by show 152 + 8 ≤ 2952; decide) hslU1]
        rfl
      args := fun r hr ↦ by
        rw [reg_kept hm0 hm1 (hsame1 r hr).1 (hsame1 r hr).2]
      r14 := (hm1.regs _ _ h141).trans (BitVec.add_zero _)
      r15 := by
        rw [show reg st1.data .r15 = _ from hm1.regs _ _ h151]
        show (eEnv m).load 1 48 8 = _
        rw [l48, hu]
        rfl }

/-- **The head** of the placed function. -/
theorem head_ok {k : Nat} (hp : FrontPlaced k) (h : HeadPre rt S σ a B m) (hu : a.urLen = 0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 69) ∧ At69 m st.data) ⟨m, Host.addrOf k⟩ := by
  have hl := pe_len
  exact head_ok_of (head_in hp.take (by omega) (by decide)) (head_label hp.take (by decide) pe_labels.2.2.2.2.2.2.2) h hu

/-- **The head of `cpu::prove_execution` for a run with unconstrained reads**: from its entry, the return with `Err(UnconstrainedReads)`. Of the function only the 69 directives before the layout
are asked to be placed. -/
theorem head_err {k k2 Sf : Nat} (hp : Placed (pe.take 69) k) (hp2 : Placed code1.code k2) (hS : Sf + 48 ≤ S)
    (hfree : FreeSpec rt Sf) (h : HeadPre rt S σ a B m) (hu : a.urLen ≠ 0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      HeadErr rt (S + hF.P + 8) σ a (a.all B m.dmem (reg m .rdx)) m st.data) ⟨m, Host.addrOf k⟩ := by
  have hl := pe_len
  have hwf := h.env_wf
  have hr0 : (eEnv m).regions[0]? = some (frm hF m) := rfl
  have hr2 : (eEnv m).regions[2]? = some (reg m .rdi, 32) := rfl
  obtain ⟨S1, x1, hx1, ⟨rfl, -, -, -, -, -⟩, S2, x2, hx2, rfl,
    ⟨hsv2, hwr2, hslE2, hslU2⟩, hrsp2, h142, h152, hcx2, htag2, hvec2⟩ := xEntry
  have hm0 : Match (eEnv m) pS m :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩
      ⟨((frame_rsp (m := m) (rest := [(reg m .rdx, 296), (reg m .rdi, 32), (reg m .rcx, 24)]) (hF.P + 8) 0).trans
        (BitVec.add_zero _)).symm, (BitVec.add_zero _).symm, (BitVec.add_zero _).symm, (BitVec.add_zero _).symm,
        trivial⟩ trivial trivial trivial
  have hlen : a.urLen < 2 ^ 64 := by rw [← h.at_.urLen]; exact LibcWitness.wordOf_lt _ _
  have l48 : (eEnv m).load 1 48 8 = BitVec.ofNat 64 a.urLen := by rw [eLoad, h.at_.urLen]
  refine hm0.df_then (exec_at (R := fun st ↦ Match (eEnv m) S1 st.data ∧ PcOk (eEnv m)
      (.cond (tz 48) ".LCpuProveExecution_13") (Host.addrOf (k + 0 + (sl pe 0 15).length)) st)
    (head_in hp (by omega) (by decide)) hx1 hwf (fun _ h ↦ by cases h) rfl hm0 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  simp only [PcOk] at hpc1
  rw [tz_eval l48 hlen, sl_len (by omega)] at hpc1
  -- `Err(UnconstrainedReads)`
  simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  refine hm1.df_then (exec_at (R := fun st ↦ Match (eEnv m) S2 st.data ∧ PcOk (eEnv m)
      (.cond (.cmp .eq .W64 (.load 3 0 8) (.lit 0)) ".LCpuProveExecution_3")
      (Host.addrOf (k + 15 + (sl pe 15 10).length)) st)
    (head_in hp (by omega) (by decide)) hx2 hwf (fun _ h ↦ by cases h) hpc1 hm1 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
  simp only [PcOk] at hpc2
  rw [sl_len (by omega), Nat.add_assoc] at hpc2
  have hcap : (SBool.cmp .eq .W64 (.load 3 0 8) (.lit 0)).eval (eEnv m) = decide (a.lanesCap = 0) := by
    show CmpOp.apply .eq .W64 ((eEnv m).load 3 0 8) (BitVec.ofNat 64 0) = _
    rw [load_rest (r := 2) rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h.at_.lanesCap,
      show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, eq0, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by rw [← h.at_.lanesCap]; exact LibcWitness.wordOf_lt _ _)]
  rw [hcap] at hpc2
  have hdf : st2.data.df = false := (hdf2.trans hdf1).trans h.run.df.df
  have hA : AtFree k a m st2 :=
    { rsp := (hm2.regs _ _ hrsp2).trans frm8
      df := hdf
      words := fun x hx ↦ hm2.bytesAt_write hr0 (by have := h.run.ok.saved x hx; omega) (hsv2 x hx)
      slotE := fun j hj ↦ by
        rw [byte_written hm2 hr0 (o := 200) (by show 200 + 8 ≤ 2952; decide) hslE2 hj]
        show some (Sym.byteOf (reg m .rdx + 0#64) j) = _
        rw [BitVec.add_zero]
      slotU := fun j hj ↦ byte_written hm2 hr0 (o := 152) (by show 152 + 8 ≤ 2952; decide) hslU2 hj
      r14 := (hm2.regs _ _ h142).trans (BitVec.add_zero _)
      r15 := (hm2.regs _ _ h152).trans l48
      pc := by
        by_cases hc : a.lanesCap = 0
        · simp only [hc, decide_true, ↓reduceIte] at hpc2
          exact .inr ⟨hc, hpc2.trans (head_label hp (by decide) pe_labels.2.2.1)⟩
        · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
          exact .inl ⟨hc, (hm2.regs _ _ hcx2).trans (BitVec.add_zero _), hpc2⟩ }
  have hs2 := h.written hm2 hwr2
  have hres : ∀ {q : BitVec 64}, InRange (reg m .rdi) 32 q → ¬ σ.own q ∧ ¬ scratchRet m (S + hF.P + 8) q ∧
      (m.dmem.get? q).isSome = true ∧ GotApart (reg m .rdi) 296 := fun hq ↦
    have h1 := h.run.obj_off (o := (reg m .rdi, 296)) (by simp) (res32 hq)
    ⟨h1.1, h1.2.1, h1.2.2, (h.run.obj (reg m .rdi, 296) (by simp)).2.2.2⟩
  have hf : Frame rt σ σ (fun q ↦ InRange (rspOf m - BitVec.ofNat 64 hF.P) hF.P q ∨
      (true = true ∧ InRange (reg m .rdi) 32 q)) (fun _ ↦ False) m st2.data :=
    ((Frame.refl (W := fun _ ↦ False) h.run.pre).ext (hm2.kept hwf) hs2
      (fun q hq ↦ hq.elim (fun hq ↦ (h.stack (scratch_ret (frame_in h.run hq))).1) fun hq ↦ (hres hq.2).1)
      fun l hl i hi hq ↦ hq.elim (fun hq ↦ h.run.pre.2.2.2.2.2 l hl i hi (scratch_ret (frame_in h.run hq)))
        fun hq ↦ (hres hq.2).2.2.2 l hl i hi (res32 hq.2)).mono (fun _ h ↦ h.elim False.elim id) fun _ h ↦ h
  have hh : HoleKept m st2.data := HoleKept.of_sameOutside hs2 fun q hq ↦
    hq.elim (fun hq ↦ (h.stack (scratch_ret (frame_in h.run hq))).2) fun hq ↦ (hres hq.2).2.2.1
  refine (tail_ret hp hp2 hS hfree h hA hf (fun q hq ↦ hq.imp (frame_in h.run) fun h ↦ h.2) (fun _ h ↦ h)
    (fun _ h ↦ h) hh).mono fun st' ⟨hpc, hrsp, σ', hE, hr⟩ ↦ ⟨hpc, hrsp, σ', hE, ?_⟩
  -- the result's words
  have hnr : NoWrap (reg m .rdi) 32 := by
    have := (h.run.obj (reg m .rdi, 296) (by simp)).2.1
    unfold NoWrap at this ⊢
    dsimp only at this
    omega
  have hw : ∀ (j : Nat) (v : Sym), 8 * j + 8 ≤ 32 → (∀ i < 8, findWrite 2 (8 * j + i) S2.mem = some (v, i)) →
      fieldOf st'.data.dmem (reg m .rdi) j = (v.eval (eEnv m)).toNat := fun j v hj hv ↦ by
    rw [← word_written hm2 hr2 hj hv]
    exact wordOf_eq_of fun i hi ↦ hr _ ((within_add hnr hj (by decide)).inRange hnr hi)
  have hw2 : ∀ i < 3, fieldOf st'.data.dmem (reg m .rdi) (i + 1) = wordOf m.dmem (off (reg m .rdx) (32 + 8 * i)) 8 := by
    intro i hi
    rw [hw (i + 1) (.load 1 (32 + 8 * i) 8) (by omega) (by
      rw [show 8 * (i + 1) = 8 + 8 * i by omega]; exact hvec2 i hi)]
    show ((eEnv m).load 1 (32 + 8 * i) 8).toNat = _
    rw [eLoad, toNat_ofNat_word]
  refine ⟨(hw 0 (.lit (2 ^ 63 + 2)) (by decide) htag2).trans ((BitVec.toNat_ofNat _ _).trans (by decide)),
      (hw2 0 (by decide)).trans h.at_.urCap,
    (hw2 1 (by decide)).trans h.at_.urBuf, (hw2 2 (by decide)).trans h.at_.urLen, fun b hb ↦ ?_⟩
  obtain ⟨hg, hn⟩ := ur_kept h.run.nodup hu hb
  exact ⟨hE.keeps b (h.run.live b hg) hn, hn⟩

/-- **The head of `cpu::prove_execution`**: from its entry, directive 69 with no unconstrained read, or the return with
`Err(UnconstrainedReads)`. -/
theorem head_spec {k k2 Sf : Nat} (hp : FrontPlaced k) (hp2 : Placed code1.code k2) (hS : Sf + 48 ≤ S)
    (hfree : FreeSpec rt Sf) (h : HeadPre rt S σ a B m) :
    Eventually (step1 Host.exe) (fun st ↦
      (a.urLen = 0 ∧ st.pc = Host.addrOf (k + 69) ∧ At69 m st.data) ∨
      (a.urLen ≠ 0 ∧ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
        HeadErr rt (S + hF.P + 8) σ a (a.all B m.dmem (reg m .rdx)) m st.data)) ⟨m, Host.addrOf k⟩ := by
  by_cases hu : a.urLen = 0
  · exact (head_ok hp h hu).mono fun _ h ↦ .inl ⟨hu, h⟩
  · exact (head_err (by have h := hp.take.take 69; rwa [List.take_take, show min 69 118 = 69 from rfl] at h) hp2 hS hfree h hu).mono fun _ h ↦ .inr ⟨hu, h⟩

end

#guard_axioms head_ok
#guard_axioms head_err
#guard_axioms head_spec

end ProverX64V3Clmul.Shim.ProveExec
