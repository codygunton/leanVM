module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.Loop

/-!
# `walk::<Mem>`'s `BitDecomposeExp` handler (x86-64): the loop's body

From the loop's head (`AtLoop j`, 2219): `w2219` stages bit `j` of `n` at `1024(%rsp)` (`0` at
`1032` and `1040`, the bit in R13) and goes to the put's lookup (2235, the cell `bb + j` below
`used`) or to its `Mem::grow` (2290); the inlined put (`put_cell` of `putBDE`) ends in a stop, the
error exit, or `.LBB484_374` (2266), where `w2266` counts `j + 1` and goes back to the head or on to
the hint loop (242). `body_step`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (WordE errBytes)
open ProverAsm.Model.Execute (Mem Fault maxCells putEach wordOf)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (Match.slotWord add_eval)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt trunc_eval slot_add' slot_off144
  putEach_error_le)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- **The loop's body**: from the head at bit `j`, the head at bit `j + 1` or the handler's end. -/
theorem body_step (hputc : PutCellOk) (hpl : Placed ExecuteMem.code k) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (hon0 : On c s L m) {x0 : Mem GPow} {nv bb nbits : Nat} (hnv : nv < 2 ^ 128)
    (hn : nbits < 128) (hbb : bb + nbits ≤ maxCells) (j : Nat) (st : MachineState)
    (hA : AtLoop c k s L m x0 nv bb nbits j st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtLoop c k s L m x0 nv bb nbits (j + 1) st' ∨
      EndAt c k s L m (putEach x0 bb nbits (expBitOf nv)) st') st := by
  obtain ⟨hpc, hj, s', hon, hstep, kl, hput, hr, hsame, h112, h96, h1400, h720, hr14⟩ := hA
  have hnw := hon.frame_noWrap
  have Hh := hon.held
  have ha : bb + j < maxCells := by omega
  have ha32 : bb + j < 2 ^ 32 := by unfold maxCells at ha; omega
  have hul : s'.mem.used < 2 ^ 64 := by have := lt_of_wordAt Hh.mem.mem.used; simpa using this
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have h14 : env.regs .r14 = BitVec.ofNat 64 j := hr14
  have hm : Match env BitDecompose.sNone st.data :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hbit : bitE.eval env = BitVec.ofNat 64 (expBitOf nv j).c0.lane.toNat := by
    rw [bitE_eval h14 (by omega) (E3.slot_load h112) (E3.slot_load h96) hnv,
      (expBitOf_lanes nv j).1]
  have hcell : cellE.eval env = BitVec.ofNat 64 (bb + j) := add_eval (E3.slot_load h1400) h14
  have hgrow := growE_eval (E3.mem_load (o := 736) Hh.mem.mem.used) hul hcell ha32
  obtain ⟨hww, hff, hw0, hw8, hw16, hrsp1, hr141, hrbx1, hr151, hrbp1, hr131⟩ := w2219_leaf
  -- At the put's start (2235 or 2290).
  have key : ∀ st1 : MachineState, Match env w2219.S0 st1.data →
      ((st1.pc = Host.addrOf (k + putBDE.iL) ∧ bb + j < s'.mem.used) ∨
        (st1.pc = Host.addrOf (k + putBDE.iG) ∧ s'.mem.used ≤ bb + j)) →
      Eventually (step1 Host.exe) (fun st' ↦ AtLoop c k s L m x0 nv bb nbits (j + 1) st' ∨
        EndAt c k s L m (putEach x0 bb nbits (expBitOf nv)) st') st1 := by
    rintro ⟨d1, pc1⟩ hm1 hi
    obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm1 hrsp1 hww hff
    have hreg : ∀ x e, w2219.S0.reg x = some e → reg d1 x = e.eval env :=
      fun x e hx ↦ hm1.regs x e hx
    have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
    have hv : WordE d1.dmem (c.slot putBDE.q) (expBitOf nv j) := by
      obtain ⟨_, e1, e2⟩ := expBitOf_lanes nv j
      refine ⟨?_, ?_, ?_⟩
      · have := Match.slotWord hm1 hb0 (o := 1024) (by decide) hw0
        rwa [hbit, E1.toNat_ofNat_lt (UInt64.toNat_lt _)] at this
      · have := Match.slotWord hm1 hb0 (o := 1032) (by decide) hw8
        rw [show putBDE.q = 1024 from rfl, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          slot_add' c 1024 8, e1]; exact this
      · have := Match.slotWord hm1 hb0 (o := 1040) (by decide) hw16
        rw [show putBDE.q = 1024 from rfl, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
          slot_add' c 1024 16, e2]; exact this
    have hrbx : reg d1 .rbx = BitVec.ofNat 64 (bb + j) := (hreg _ _ hrbx1).trans hcell
    have hr15 : reg d1 .r15 = BitVec.ofNat 64 (bb + j) :=
      (hreg _ _ hr151).trans (trunc_eval hcell ha32)
    have hrbp : reg d1 .rbp = c.ma := (hreg _ _ hrbp1).trans ((eval_ptr
      (c.env_base_fixed st.data [] [] 0 (j := 2) rfl) 0).trans (BitVec.add_zero _))
    have hr13 : reg d1 .r13 = BitVec.ofNat 64 (expBitOf nv j).c0.lane.toNat :=
      (hreg _ _ hr131).trans hbit
    have hr14d : reg d1 .r14 = BitVec.ofNat 64 j := (hreg _ _ hr141).trans h14
    have hPS : PutSt c true s L m putBDE.rs d1 s' d1 :=
      ⟨hon0, hon1, Step.trans hon0 hon hstep hst1, kl.trans kl1,
        ⟨hr, hsame.1, hsame.2.1, hsame.2.2.1, hsame.2.2.2⟩, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    -- The slots the loop reads, kept by `w2219` and by the put.
    have keep1 : ∀ {o n w : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
        (w2219Lim.all (fun q ↦ if q.1 = 0 then decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)
          else decide (q.2.2 ≤ ((fixedSizes ++ ([] : List Region).map (·.2))[q.1]?).getD 0)) = true) →
        WordAt st.data.dmem (c.slot o) n w → WordAt d1.dmem (c.slot o) n w :=
      fun hle hn' hmiss hw ↦ hon.slot_kept hwf hm1 hww (by simp) hle hn' hmiss hw
    have k112 := keep1 (o := 112) (by decide) (by decide) (by decide) h112
    have k96 := keep1 (o := 96) (by decide) (by decide) (by decide) h96
    have k1400 := keep1 (o := 1400) (by decide) (by decide) (by decide) h1400
    have k720 := keep1 (o := 720) (by decide) (by decide) (by decide) h720
    have hput1 : ∀ {i : Nat}, (i = putBDE.iL ∧ bb + j < s'.mem.used) ∨
        (i = putBDE.iG ∧ s'.mem.used ≤ bb + j) →
        Eventually (step1 Host.exe)
          (PutPost c k true s L m putBDE d1 s' (bb + j) (expBitOf nv j))
          ⟨d1, Host.addrOf (k + i)⟩ := fun hi' ↦
      hputc k hpl c hG hC hSp putBDE true putBDE_walks.toPutLookWalks s s' L m d1 hPS (bb + j)
        (expBitOf nv j) ha hr15 hrbx (fun _ ↦ hrbp) hv hv hr13
        (by rw [(expBitOf_lanes nv j).2.1]; rfl) (by rw [(expBitOf_lanes nv j).2.2]; rfl) _
        (hi'.imp_right fun h ↦ ⟨h.1, h.2, putBDE_walks⟩)
    have hrun : Eventually (step1 Host.exe)
        (PutPost c k true s L m putBDE d1 s' (bb + j) (expBitOf nv j)) ⟨d1, pc1⟩ := by
      rcases hi with ⟨h, hlt⟩ | ⟨h, hge⟩
      · simp only at h; rw [h]; exact hput1 (.inl ⟨rfl, hlt⟩)
      · simp only at h; rw [h]; exact hput1 (.inr ⟨rfl, hge⟩)
    refine hrun.bind fun st2 hpost ↦ ?_
    rcases hpost with hstop | ⟨hpc2, kl2, s'', eb, f, hon2, hstep2, herr, hfresh, hputE, hks, hes⟩ |
      ⟨hpc2, s'', hPS2, hputO, -⟩
    · exact .done _ (.inr (.inr (hstop.imp (And.imp_left fun ⟨f, he⟩ ↦ ⟨f, putEach_error_le x0 bb (expBitOf nv) (n := j + 1)
        (by rw [putEach_succ, hput]; exact he) (by omega)⟩))))
    · refine .done _ (.inr (.inl ⟨kl2, .inr ⟨hpc2, s'', eb, f, hon2, hstep2, herr, hfresh, ?_, hks,
        hes⟩⟩))
      refine putEach_error_le x0 bb (expBitOf nv) (n := j + 1) ?_ (by omega)
      rw [putEach_succ, hput]
      exact hputE
    · -- `.LBB484_374` (2266): `j + 1`, then the head or the hint loop.
      have hpc2' : st2.pc = Host.addrOf (k + 2266) := by rcases hpc2 with h | h <;> exact h
      have hon2 := hPS2.on
      have keep2 : ∀ {o n w : Nat}, o + 8 + n ≤ frameBytes → 0 < n → (o + n ≤ 144 ∨ 248 ≤ o) →
          WordAt d1.dmem (c.slot o) n w → WordAt st2.data.dmem (c.slot o) n w :=
        fun hle hn' ho hw ↦ wordAt_keep hw fun p hp ↦
          hPS2.frame p (E3.slot_above hnw hle hn' hp) (slot_off144 hnw hle hn' ho hp)
      have l112 := keep2 (by decide) (by decide) (by decide) k112
      have l96 := keep2 (by decide) (by decide) (by decide) k96
      have l1400 := keep2 (by decide) (by decide) (by decide) k1400
      have l720 := keep2 (by decide) (by decide) (by decide) k720
      have h14' : reg st2.data .r14 = BitVec.ofNat 64 j :=
        (hPS2.regs .r14 (by simp [putBDE])).trans hr14d
      set env2 := c.env st2.data [] [] 0 with henv2
      have hwf2 : env2.WFRo := hon2.env_wf (by simp) (by simp) (by simp)
      have hm2 : Match env2 BitDecompose.sNone st2.data :=
        hon2.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
      have hnl : nbits < 2 ^ 64 := by omega
      have hcond := nextE_eval (env := env2) h14' (E3.slot_load l720) (by omega) hnl
      obtain ⟨hmem3, hrsp3, hr143⟩ := w2266_leaf
      have hstep3 : ∀ st3 : MachineState, Match env2 w2266.S0 st3.data →
          On c s'' L st3.data ∧ st3.data.dmem = st2.data.dmem ∧ Step c s s'' [] m st3.data ∧
            KeepsLocals c true m st3.data := fun st3 hm3 ↦ by
        obtain ⟨hd3, -, -, hon3⟩ := hon2.leaf_quiet hwf2 hm3 hmem3 hrsp3
        refine ⟨hon3, hd3, Step.trans hon0 hon2 hPS2.step (Step.of_fixed hon2
          (fun p hp ↦ by rw [hd3]; exact hp) (W := fun _ ↦ False) (fun p _ ↦ by rw [hd3])
          (fun _ hp ↦ hp.elim)), fun p hp ↦ by rw [hd3]; exact hPS2.keeps p hp⟩
      have hput2 : putEach x0 bb (j + 1) (expBitOf nv) = .ok s''.mem := by
        rw [putEach_succ, hput]; exact hputO
      obtain ⟨hr2, hks2, hes2, hrh2, hhk2⟩ := hPS2.same
      refine walk_then hpl w2266 hwf2 ⟨trivial, trivial, trivial⟩ hpc2' hm2
        ⟨fun st3 ⟨hm3, ⟨hc3, _⟩, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, ⟨hc3, _⟩, hpc3⟩ ↦ ?_, trivial⟩
      · obtain ⟨hon3, hd3, hst3, kl3⟩ := hstep3 st3 hm3
        have hne : nbits ≠ j + 1 := by
          have h' : ((SBool.cmp .eq .W64 (.load 0 728 8)
              (.bin .add .W64 (.reg .r14) (.lit 1))).not).eval env2 = true := hc3
          rw [hcond] at h'
          simpa using h'
        refine .done _ (.inl ⟨hpc3, by omega, s'', hon3, hst3, kl3, hput2, hr2,
          ⟨hks2, hes2, hrh2, hhk2⟩, hd3 ▸ l112, hd3 ▸ l96, hd3 ▸ l1400, hd3 ▸ l720, ?_⟩)
        rw [show reg st3.data .r14 = _ from hm3.regs .r14 _ hr143]
        exact add_eval (env := env2) (e1 := .reg .r14) (e2 := .lit 1) h14' rfl
      · obtain ⟨hon3, -, hst3, kl3⟩ := hstep3 st3 hm3
        have he : nbits = j + 1 := by
          have h' : ((SBool.cmp .eq .W64 (.load 0 728 8)
              (.bin .add .W64 (.reg .r14) (.lit 1))).not).eval env2 = false := hc3
          rw [hcond] at h'
          simpa using h'
        refine .done _ (.inr (.inl ⟨kl3, .inl ⟨hpc3, s'', hon3, hst3, ?_, hr2,
          ⟨hks2, hes2, hrh2, hhk2⟩⟩⟩))
        rw [he, hput2]
  refine walk_then hpl w2219 hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ key st1 hm1 (.inr ⟨hpc1, by
        have h' : growE.eval env = true := hc1
        rw [hgrow] at h'
        simpa using h'⟩),
      fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ key st1 hm1 (.inl ⟨hpc1, by
        have h' : growE.eval env = false := hc1
        rw [hgrow] at h'
        simpa using h'⟩), trivial⟩

#guard_axioms body_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp
