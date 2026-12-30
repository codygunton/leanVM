module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.LoopStates
public import ProverX64V3Clmul.Execute.WalkMem.E2.PopCall

/-!
# `walk::<Mem>`'s `WitnessStack` and `WitnessHeap` handlers (x86-64): the values' loop

- `body_step`: from the head at value `j` (`AtHead`), the walk `HeadLeaf` describes, the inlined
  put (`put_cell`), the walk `NextLeaf` describes: the head at `j + 1`, or the end (`EndAt`).
- `loop_run`: the loop to its end.

The walks are the handler's (`LoopWalks`); their leaves' facts are checked in each handler's walks
module.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Witness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (WordE)
open ProverAsm.Model.Execute (RHint Mem Fault maxCells putRun runHint)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt trunc_eval sNone slot_add')
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (Match.slotWord add_eval)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s1 : LS} {L : Nat} {m1 : MachineData}

/-! ## The loop -/


/-- **The loop runs to its end**, given its body: from the head at value `j`, the head at `j + 1`
or the end. -/
theorem loop_run {iH : Nat} {ptr : BitVec 64} {b : Nat} {vs : List E}
    (body : ∀ j st, AtHead c k iH s1 L m1 ptr b vs j st → Eventually (step1 Host.exe)
      (fun st' ↦ AtHead c k iH s1 L m1 ptr b vs (j + 1) st' ∨
        EndAt c k s1 L m1 (putRun s1.mem b vs) st') st) :
    ∀ j st, AtHead c k iH s1 L m1 ptr b vs j st →
      Eventually (step1 Host.exe) (EndAt c k s1 L m1 (putRun s1.mem b vs)) st := by
  suffices h : ∀ d j st, vs.length - j = d → AtHead c k iH s1 L m1 ptr b vs j st →
      Eventually (step1 Host.exe) (EndAt c k s1 L m1 (putRun s1.mem b vs)) st from
    fun j st ↦ h _ j st rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j st hd hA
    refine (body j st hA).bind fun st' h' ↦ ?_
    rcases h' with h' | h'
    · exact ih (vs.length - (j + 1)) (by have := hA.2.1; omega) (j + 1) st' rfl h'
    · exact .done _ h'

/-- **The loop's body**: from the head at value `j`, the head at `j + 1` or the end. -/
theorem body_step (hputc : PutCellOk) (hpl : Placed ExecuteMem.code k)
    (hG : MemGrowSpec c.rt c.S) (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    {iH iX : Nat} {P : PutCode} (W : LoopWalks iH iX P) (hon1 : On c s1 L m1) {ptr : BitVec 64}
    {b : Nat} {vs : List E} (hV : Vals c m1.dmem ptr vs) (hb : b + vs.length ≤ maxCells)
    (j : Nat) (st : MachineState) (hA : AtHead c k iH s1 L m1 ptr b vs j st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtHead c k iH s1 L m1 ptr b vs (j + 1) st' ∨
      EndAt c k s1 L m1 (putRun s1.mem b vs) st') st := by
  obtain ⟨hpc, hj, s2, hon, hstep, kl, hput, hr, hsame, hrbx, hr13, hr14, hr15, hrbp⟩ := hA
  obtain ⟨hq, hqS, hPr, hPrr, hPmr, hPpre, he0, he8, he16, hrs, hiN, hiN2⟩ := W.code
  obtain ⟨SH, cutsH, hwH, hSH⟩ := W.head
  obtain ⟨SN, cutsN, hwN, hSN⟩ := W.next
  have Hh := hon.held
  have ha : b + j < maxCells := by omega
  have ha32 : b + j < 2 ^ 32 := by unfold maxCells at ha; omega
  have ha28 : b + j < 2 ^ 28 := by unfold maxCells at ha; omega
  have hlen : vs.length ≤ 2 ^ 28 := by unfold maxCells at hb; omega
  have hul : s2.mem.used < 2 ^ 64 := by have := lt_of_wordAt Hh.mem.mem.used; simpa using this
  -- The value `j`: its 24 bytes at `a`, the plan's reads, kept since the pop.
  set a := ptr + BitVec.ofNat 64 (24 * j) with ha_def
  have hnwP := hV.nw
  unfold NoWrap at hnwP
  have haN : a.toNat = ptr.toNat + 24 * j :=
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  have hnwA : NoWrap a 24 := by unfold NoWrap; rw [haN]; omega
  have hreadsA : ∀ q < 24, c.K.reads (a + BitVec.ofNat 64 q) := hV.reads j hj
  have hval : WordE st.data.dmem a vs[j] :=
    wordE_of_reads hreadsA (fun p hp ↦ hstep.reads_kept hon1 hon hp) (hV.val j hj)
  -- The head's walk.
  set env := c.env st.data [(a, 24)] [5] 0 with henv
  have hb5 : env.regions[5]? = some (a, 24) := rfl
  have hwf : env.WFRo := by
    refine hon.env_wf_ro (fun e he ↦ ?_) (fun j hj ↦ by simp at hj; subst hj; simp)
    rw [List.mem_singleton] at he
    subst he
    refine ⟨⟨fun q hq ↦ (Hh.readsOk _ (hreadsA q hq)).2.1, hnwA⟩, fun r hr ↦ ?_⟩
    exact apart_of_forall hnwA (hon.fixed_noWrap hr) (by show 0 < 24; decide) (c.fixedRegs_pos r hr)
      fun q hq hin ↦ Hh.reads _ ⟨r, List.mem_append_left _ hr, hin⟩ (hreadsA q hq)
  have hm : Match env sHead st.data := by
    refine hon.handler_match (regs := [(.rbp, .ptr 2 0)]) (ws := [])
      (al := [(.bin .add .W64 (.reg .rbx) (.reg .r13), 5, 0)]) (labs := [])
      (bd := [alignFactAt 0 1688 16, alignFactAt 0 1032 16]) (by simp) (fun q hq ↦ ?_)
      (fun p hp ↦ ?_) (by simp) (fun p hp ↦ ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hon.alignAt (by decide) (by decide)
      · exact hon.alignAt (by decide) (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact hrbp.trans ((eval_ptr (c.env_base_fixed st.data _ [5] _ (j := 2) rfl) 0).trans
        (BitVec.add_zero _)).symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      show BinOp.apply .add .W64 (reg st.data .rbx) (reg st.data .r13) = _
      rw [hrbx, hr13, Env.base_eq hb5]
      simp [BinOp.apply, ha_def]
  have hl0 : env.load 5 0 8 = BitVec.ofNat 64 vs[j].c0.lane.toNat :=
    load_of_wordAt (o := 0) (Env.base_eq hb5) (by
      have h0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
      rw [h0]; exact hval.1)
  have hl8 : env.load 5 8 8 = BitVec.ofNat 64 vs[j].c1.lane.toNat :=
    load_of_wordAt (o := 8) (Env.base_eq hb5) hval.2.1
  have hl16 : env.load 5 16 8 = BitVec.ofNat 64 vs[j].c2.lane.toNat :=
    load_of_wordAt (o := 16) (Env.base_eq hb5) hval.2.2
  have hgrow : headC.eval env = decide (s2.mem.used ≤ b + j) :=
    headC_eval (E3.mem_load (o := 736) Hh.mem.mem.used) hul hr15 ha32
  obtain ⟨hrsp1, hrbx1, hr131, hr141, hr151, hrbp1, w0, w8, w16, wS0, wS8, wS16, hww, hff⟩ := hSH
  obtain ⟨hmemN, hrspN, hrbxN, hr13N, hr14N, hr15N, hrbpN⟩ := hSN
  -- At the put's start (the lookup or `Mem::grow`).
  have key : ∀ st1 : MachineState, Match env SH st1.data →
      ((st1.pc = Host.addrOf (k + P.iL) ∧ b + j < s2.mem.used) ∨
        (st1.pc = Host.addrOf (k + P.iG) ∧ s2.mem.used ≤ b + j)) →
      Eventually (step1 Host.exe) (fun st' ↦ AtHead c k iH s1 L m1 ptr b vs (j + 1) st' ∨
        EndAt c k s1 L m1 (putRun s1.mem b vs) st') st1 := by
    rintro ⟨d1, pc1⟩ hm1 hi
    obtain ⟨hon', kl', hst'⟩ := hon.leaf hwf hm1 hrsp1 hww hff
    have hreg : ∀ x e, SH.reg x = some e → reg d1 x = e.eval env := fun x e hx ↦ hm1.regs x e hx
    have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
    have e8 : ∀ o, c.slot o + 8#64 = c.slot (o + 8) := fun o ↦ slot_add' c o 8
    have e16 : ∀ o, c.slot o + 16#64 = c.slot (o + 16) := fun o ↦ slot_add' c o 16
    have lane : ∀ {o : Nat} {e : Sym} {x : UInt64}, o + 16 ≤ frameBytes → SlotW SH o e →
        e.eval env = BitVec.ofNat 64 x.toNat → WordAt d1.dmem (c.slot o) 8 x.toNat :=
      fun ho hw he ↦ by
        have := Match.slotWord hm1 hb0 ho hw
        rwa [he, E1.toNat_ofNat_lt (UInt64.toNat_lt _)] at this
    have hv : WordE d1.dmem (c.slot 1024) vs[j] :=
      ⟨lane (by decide) w0 hl0, by rw [e8]; exact lane (by decide) w8 hl8,
        by rw [e16]; exact lane (by decide) w16 hl16⟩
    have hvS : WordE d1.dmem (c.slot 1680) vs[j] :=
      ⟨lane (by decide) wS0 hl0, by rw [e8]; exact lane (by decide) wS8 hl8,
        by rw [e16]; exact lane (by decide) wS16 hl16⟩
    have hr15d : reg d1 .r15 = BitVec.ofNat 64 (b + j) :=
      (hreg _ _ hr151).trans (trunc_eval (e := .reg .r15) hr15 ha32)
    have hrbpd : reg d1 .rbp = c.ma := (hreg _ _ hrbp1).trans ((eval_ptr
      (c.env_base_fixed st.data _ [5] _ (j := 2) rfl) 0).trans (BitVec.add_zero _))
    have hPS : PutSt c true s1 L m1 P.rs d1 s2 d1 :=
      ⟨hon1, hon', Step.trans hon1 hon hstep hst', kl.trans kl',
        ⟨hr, hsame.1, hsame.2.1, hsame.2.2.1, hsame.2.2.2⟩, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    have hput1 : ∀ {i : Nat}, (i = P.iL ∧ b + j < s2.mem.used) ∨
        (i = P.iG ∧ s2.mem.used ≤ b + j) →
        Eventually (step1 Host.exe) (PutPost c k true s1 L m1 P d1 s2 (b + j) vs[j])
          ⟨d1, Host.addrOf (k + i)⟩ := fun hi' ↦
      hputc k hpl c hG hC hSp P true W.put.toPutLookWalks s1 s2 L m1 d1 hPS (b + j) vs[j] ha
        (by rw [hPr]; exact hr15d) (by rw [hPrr]; exact hr15d) (fun _ ↦ by rw [hPmr]; exact hrbpd)
        (by rw [hq]; exact hv) (by rw [hqS]; exact hvS)
        (by rw [he0]; exact E3.slot_load (o := 1024) hv.1)
        (by rw [he8]; have h := hv.2.1; rw [e8] at h; exact E3.slot_load h)
        (by rw [he16]; have h := hv.2.2; rw [e16] at h; exact E3.slot_load h) _
        (hi'.imp_right fun h ↦ ⟨h.1, h.2, W.put⟩)
    have hrun : Eventually (step1 Host.exe) (PutPost c k true s1 L m1 P d1 s2 (b + j) vs[j])
        ⟨d1, pc1⟩ := by
      rcases hi with ⟨h, hlt⟩ | ⟨h, hge⟩
      · simp only at h; rw [h]; exact hput1 (.inl ⟨rfl, hlt⟩)
      · simp only at h; rw [h]; exact hput1 (.inr ⟨rfl, hge⟩)
    refine hrun.bind fun st2 hpost ↦ ?_
    have hrunE : ∀ {f}, s2.mem.put (b + j) vs[j] = .error f → putRun s1.mem b vs = .error f := fun {f} he ↦ by
      have h1 : putRun s1.mem b (vs.take (j + 1)) = .error f := by
        rw [putRun_take_succ _ _ _ hj, hput]; exact he
      have := putRun_error_le s1.mem b vs h1 (n' := vs.length) (by omega)
      rwa [List.take_of_length_le (le_refl _)] at this
    rcases hpost with hstop | ⟨hpc2, kl2, s3, eb, f, hon2, hstep2, herr, hfresh, hputE, hks, hes⟩ |
      ⟨hpc2, s3, hPS2, hputO, -⟩
    · exact .done _ (.inr (.inr (hstop.imp (And.imp_left fun ⟨f, he⟩ ↦ ⟨f, hrunE he⟩))))
    · refine .done _ (.inr (.inl ⟨kl2, .inr ⟨hpc2, s3, eb, f, hon2, hstep2, herr, hfresh, hrunE hputE, hks,
        hes⟩⟩))
    · -- The continuation `iX`: the next value, or the hint loop.
      have hpc2' : st2.pc = Host.addrOf (k + iX) := by
        rcases hpc2 with h | h
        · rw [h, hiN]
        · rw [h, hiN2]
      have hon2 := hPS2.on
      have kept : ∀ x ∈ ([.rbx, .r13, .r14, .r15, .rbp] : List Reg64), reg st2.data x = reg d1 x :=
        fun x hx ↦ hPS2.regs x (by rw [hrs]; exact hx)
      have hbx2 : reg st2.data .rbx = ptr :=
        (kept .rbx (by simp)).trans ((hreg _ _ hrbx1).trans hrbx)
      have h132 : reg st2.data .r13 = BitVec.ofNat 64 (24 * j) :=
        (kept .r13 (by simp)).trans ((hreg _ _ hr131).trans hr13)
      have h142 : reg st2.data .r14 = BitVec.ofNat 64 (24 * vs.length) :=
        (kept .r14 (by simp)).trans ((hreg _ _ hr141).trans hr14)
      have h152 : reg st2.data .r15 = BitVec.ofNat 64 (b + j) := (kept .r15 (by simp)).trans hr15d
      have hbp2 : reg st2.data .rbp = c.ma := (kept .rbp (by simp)).trans hrbpd
      set env2 := c.env st2.data [] [] 0 with henv2
      have hwf2 : env2.WFRo := hon2.env_wf (by simp) (by simp) (by simp)
      have hm2 : Match env2 sNone st2.data :=
        hon2.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
      have hcond := nextC_eval (env := env2) h142 h132 (by omega) (by omega)
      have hstep3 : ∀ st3 : MachineState, Match env2 SN st3.data →
          On c s3 L st3.data ∧ Step c s1 s3 [] m1 st3.data ∧
            KeepsLocals c true m1 st3.data := fun st3 hm3 ↦ by
        obtain ⟨hd3, -, -, hon3⟩ := hon2.leaf_quiet hwf2 hm3 hmemN hrspN
        refine ⟨hon3, Step.trans hon1 hon2 hPS2.step (Step.of_fixed hon2
          (fun p hp ↦ by rw [hd3]; exact hp) (W := fun _ ↦ False) (fun p _ ↦ by rw [hd3])
          (fun _ hp ↦ hp.elim)), fun p hp ↦ by rw [hd3]; exact hPS2.keeps p hp⟩
      have hput2 : putRun s1.mem b (vs.take (j + 1)) = .ok s3.mem := by
        rw [putRun_take_succ _ _ _ hj, hput]; exact hputO
      obtain ⟨hr2, hks2, hes2, hrh2, hhk2⟩ := hPS2.same
      refine walk_then hpl hwN hwf2 ⟨trivial, trivial, trivial⟩ hpc2' hm2
        ⟨fun st3 ⟨hm3, ⟨hc3, _⟩, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, ⟨hc3, _⟩, hpc3⟩ ↦ ?_, trivial⟩
      · obtain ⟨hon3, hst3, kl3⟩ := hstep3 st3 hm3
        have hne : vs.length ≠ j + 1 := by
          have h' : nextC.eval env2 = true := hc3
          rw [hcond] at h'
          simpa using h'
        have hreg3 : ∀ x e, SN.reg x = some e → reg st3.data x = e.eval env2 :=
          fun x e hx ↦ hm3.regs x e hx
        refine .done _ (.inl ⟨hpc3, by omega, s3, hon3, hst3, kl3, hput2, hr2,
          ⟨hks2, hes2, hrh2, hhk2⟩, (hreg3 _ _ hrbxN).trans hbx2, ?_,
          (hreg3 _ _ hr14N).trans h142, ?_, (hreg3 _ _ hrbpN).trans hbp2⟩)
        · rw [hreg3 _ _ hr13N, add_eval (env := env2) (e1 := .lit 24) (e2 := .reg .r13) rfl h132]
          congr 1; ring
        · rw [hreg3 _ _ hr15N]
          show BinOp.apply .add .W32 (reg st2.data .r15) (BitVec.ofNat 64 1) = _
          rw [h152, add32_one (by omega), Nat.add_assoc]
      · obtain ⟨hon3, hst3, kl3⟩ := hstep3 st3 hm3
        have he : vs.length = j + 1 := by
          have h' : nextC.eval env2 = false := hc3
          rw [hcond] at h'
          simpa using h'
        refine .done _ (.inr (.inl ⟨kl3, .inl ⟨hpc3, s3, hon3, hst3, ?_, hr2,
          ⟨hks2, hes2, hrh2, hhk2⟩⟩⟩))
        rw [← hput2, List.take_of_length_le (show vs.length ≤ j + 1 by omega)]
  refine walk_then hpl hwH hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ key st1 hm1 (.inr ⟨hpc1, by
        have h' : headC.eval env = true := hc1
        rw [hgrow] at h'
        simpa using h'⟩),
      fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ key st1 hm1 (.inl ⟨hpc1, by
        have h' : headC.eval env = false := hc1
        rw [hgrow] at h'
        simpa using h'⟩), trivial⟩

#guard_axioms body_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Witness
