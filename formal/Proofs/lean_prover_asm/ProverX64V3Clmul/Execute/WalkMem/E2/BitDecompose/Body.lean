module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Bits
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell

/-!
# `walk::<Mem>`'s `BitDecompose` handler (x86-64): the loop's body

From the loop's head (`AtLoop j`, 2109): `w2109` stages bit `j` of the word (`word_bit`) at
`1024(%rsp)` (`0` at `1032` and `1040`) and goes to the put's lookup (2130, the cell `bb + j`
below `used`) or to its `Mem::grow` (2185); the inlined put (`put_cell` of `putBD`) ends in a stop,
the error exit, or `.LBB484_356` (2161), where `w2161` counts `j + 1` and goes back to the head or
on to the hint loop (242). `body_step`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (WordE errBytes)
open ProverAsm.Model.Execute (Mem Fault maxCells putEach wordBit wordOf)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (Match.slotWord add_eval)

@[expose] public section

/-! ## The bit -/

/-- A shift count's mask: `j mod 64`, `j` below `256`. -/
theorem shiftCount_W64 (j : Nat) :
    shiftCount .W64 (BitVec.ofNat 64 j) = j % 64 := by
  unfold shiftCount
  rw [show shiftMask .W64 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The bit's word: its first lane the bit, the others zero. -/
theorem bitOf_lanes (v : E) (j : Nat) : (bitOf v j).c0.lane.toNat = wordBit v j ∧
    (bitOf v j).c1.lane.toNat = 0 ∧ (bitOf v j).c2.lane.toNat = 0 := by
  refine ⟨?_, rfl, rfl⟩
  show (UInt64.ofNat (wordBit v j)).toNat = wordBit v j
  rw [UInt64.toNat_ofNat']
  have : wordBit v j < 2 := by unfold wordBit; exact Nat.mod_lt _ (by decide)
  exact Nat.mod_eq_of_lt (by omega)

section
variable [Kraken.Labels] {env : Env}

/-- `u32` truncation of a value below `2^32`. -/
theorem trunc_eval {e : Sym} {a : Nat} (h : e.eval env = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    (Sym.un .trunc .W32 e).eval env = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  show (((e.eval env).setWidth 32).setWidth 64).toNat = _
  rw [h]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- `j >> 6`, `j` in RBP. -/
theorem laneS_eval {j : Nat} (h : env.regs .rbp = BitVec.ofNat 64 j) (hj : j < 2 ^ 32) :
    laneS.eval env = BitVec.ofNat 64 (j / 64) := by
  apply BitVec.eq_of_toNat_eq
  have hs : shiftCount .W32 (BitVec.ofNat 64 6) = 6 := by decide
  show (((((env.regs .rbp).setWidth 32).setWidth 64).setWidth 32).ushiftRight
    (shiftCount .W32 (BitVec.ofNat 64 6)) |>.setWidth 64).toNat = _
  rw [h, hs]
  simp only [BitVec.toNat_setWidth, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- **The lane of bit `j`**: slot `112`'s, `120`'s or `96`'s word by `j / 64`. -/
theorem laneSel_eval {j : Nat} (h : env.regs .rbp = BitVec.ofNat 64 j) (hj : j < 192)
    {x0 x1 x2 : BitVec 64} (h0 : env.load 0 120 8 = x0) (h1 : env.load 0 128 8 = x1)
    (h2 : env.load 0 104 8 = x2) :
    laneSel.eval env = [x0, x1, x2].getD (j / 64) 0 := by
  have hl := laneS_eval h (by omega)
  show (if CmpOp.apply .eq .W64 (laneS.eval env) (BitVec.ofNat 64 0) then env.load 0 120 8
    else if CmpOp.apply .eq .W64 (laneS.eval env) (BitVec.ofNat 64 1) then env.load 0 128 8
    else env.load 0 104 8) = _
  rw [hl, h0, h1, h2]
  rcases (show j / 64 = 0 ∨ j / 64 = 1 ∨ j / 64 = 2 by omega) with hq | hq | hq <;> rw [hq] <;>
    simp [CmpOp.apply]

/-- **Bit `j` of the lane `x`**, `j` in RBP. -/
theorem bitS_eval {j : Nat} (h : env.regs .rbp = BitVec.ofNat 64 j) {x : BitVec 64}
    (hx : laneSel.eval env = x) : bitS.eval env = BitVec.ofNat 64 (x.toNat >>> (j % 64) % 2) := by
  apply BitVec.eq_of_toNat_eq
  show ((((((laneSel.eval env).setWidth 64).ushiftRight
    (shiftCount .W64 (env.regs .rbp))).setWidth 64).setWidth 32 &&&
      (BitVec.ofNat 64 1).setWidth 32).setWidth 64).toNat = _
  rw [hx, h, shiftCount_W64 j]
  have hx' := x.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.ushiftRight_eq,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.and_one_is_mod]
  rw [Nat.mod_eq_of_lt hx']
  omega

/-- `used ≤ bb + j`, the cell `cellS`. -/
theorem growC_eval {used a : Nat} (hu : env.load 2 736 8 = BitVec.ofNat 64 used)
    (hul : used < 2 ^ 64) (hc : cellS.eval env = BitVec.ofNat 64 a) (hcl : a < 2 ^ 32) :
    growC.eval env = decide (used ≤ a) := by
  have ht := trunc_eval hc hcl
  show (CmpOp.apply .ult .W64 (env.load 2 736 8) ((Sym.un .trunc .W32 cellS).eval env) ||
    CmpOp.apply .eq .W64 (env.load 2 736 8) ((Sym.un .trunc .W32 cellS).eval env)) = _
  rw [ht, hu]
  have hcl' : a < 2 ^ 64 := by omega
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hul,
    Nat.mod_eq_of_lt hcl']
  by_cases h : used = a
  · subst h; simp
  · have hne : (BitVec.ofNat 64 used == BitVec.ofNat 64 a) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hul,
        Nat.mod_eq_of_lt hcl'] at this
      exact h this
    rw [hne, Bool.or_false]
    exact decide_eq_decide.mpr (by omega)

/-- `j + 1` is not `nbits` (slot `720`). -/
theorem nextC_eval {j nbits : Nat} (h : env.regs .rbp = BitVec.ofNat 64 j)
    (hn : env.load 0 728 8 = BitVec.ofNat 64 nbits) (hj : j + 1 < 2 ^ 64) (hnl : nbits < 2 ^ 64) :
    ((SBool.cmp .eq .W64 (.load 0 728 8) (.bin .add .W64 (.reg .rbp) (.lit 1))).not).eval env =
      !decide (nbits = j + 1) := by
  show (!CmpOp.apply .eq .W64 (env.load 0 728 8)
    (BinOp.apply .add .W64 (env.regs .rbp) (BitVec.ofNat 64 1))) = _
  rw [hn, h]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  congr 1
  by_cases he : nbits = j + 1
  · subst he; simp
  · rw [decide_eq_false he, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl, Nat.mod_eq_of_lt hj] at this
    exact he this

end

/-- `word_bit`'s lane, the word's lanes as the walk loads them. -/
theorem wordBit_eq (v : E) {j : Nat} (hj : j < 192) :
    wordBit v j = ([BitVec.ofNat 64 v.c0.lane.toNat, BitVec.ofNat 64 v.c1.lane.toNat,
      BitVec.ofNat 64 v.c2.lane.toNat].getD (j / 64) 0).toNat >>> (j % 64) % 2 := by
  unfold wordBit
  rcases (show j / 64 = 0 ∨ j / 64 = 1 ∨ j / 64 = 2 by omega) with hq | hq | hq <;> rw [hq] <;>
    simp only [List.getD_cons_zero, List.getD_cons_succ] <;>
    rw [E1.toNat_ofNat_lt (UInt64.toNat_lt _)]

/-! ## The body -/

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

omit [Host] in
/-- A slot moved by `n` bytes. -/
theorem slot_add' (c : Ctx) (o n : Nat) : c.slot o + BitVec.ofNat 64 n = c.slot (o + n) := by
  unfold Ctx.slot
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Host] in
/-- A slot before `144(%rsp)` or past its `104` bytes misses them. -/
theorem slot_off144 (hnw : NoWrap (c.R - 8#64) frameBytes) {o n : Nat}
    (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n) (ho : o + n ≤ 144 ∨ 248 ≤ o) {p : BitVec 64}
    (hp : InRange (c.slot o) n p) : ¬ InRange (c.slot 144) errBytes p := fun h' ↦ by
  have a := slot_range hnw hle hn hp
  have b := slot_range hnw (o := 144) (n := errBytes) (by decide) (by decide) h'
  have : errBytes = 104 := rfl
  omega

/-- **The loop's body**: from the head at bit `j`, the head at bit `j + 1` or the handler's end. -/
theorem body_step (hputc : PutCellOk) (hpl : Placed ExecuteMem.code k) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (hon0 : On c s L m) {x0 : Mem GPow} {v : E} {bb nbits : Nat} (hn : nbits ≤ 192)
    (hbb : bb + nbits ≤ maxCells) (j : Nat) (st : MachineState)
    (hA : AtLoop c k s L m x0 v bb nbits j st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtLoop c k s L m x0 v bb nbits (j + 1) st' ∨
      EndAt c k s L m (putEach x0 bb nbits (bitOf v)) st') st := by
  obtain ⟨hpc, hj, s', hon, hstep, kl, hput, hr, hsame, h112, h120, h96, h1408, h720, hrbp⟩ := hA
  have hnw := hon.frame_noWrap
  have Hh := hon.held
  have ha : bb + j < maxCells := by omega
  have ha32 : bb + j < 2 ^ 32 := by unfold maxCells at ha; omega
  have hul : s'.mem.used < 2 ^ 64 := by have := lt_of_wordAt Hh.mem.mem.used; simpa using this
  set env := c.env st.data [] [] (Host.addrOf (k + 8090)).toBitVec with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hbp : env.regs .rbp = BitVec.ofNat 64 j := hrbp
  have hm : Match env s2109 st.data := by
    refine hon.handler_match (regs := []) (ws := []) (al := []) (labs := [])
      (bd := (laneS, 3) :: alignW) (by simp) (fun q hq ↦ ?_) (by simp) (by simp) (by simp)
    rcases List.mem_cons.mp hq with rfl | hq
    · show (laneS.eval env).toNat < 3
      rw [laneS_eval hbp (by omega), E1.toNat_ofNat_lt (by omega)]
      omega
    · exact alignW_ok hon q hq
  -- The bit, from the word's lanes.
  have hx : laneSel.eval env = [BitVec.ofNat 64 v.c0.lane.toNat, BitVec.ofNat 64 v.c1.lane.toNat,
      BitVec.ofNat 64 v.c2.lane.toNat].getD (j / 64) 0 :=
    laneSel_eval hbp (by omega) (E3.slot_load h112) (E3.slot_load h120) (E3.slot_load h96)
  have hbit : bitS.eval env = BitVec.ofNat 64 (bitOf v j).c0.lane.toNat := by
    rw [bitS_eval hbp hx, (bitOf_lanes v j).1, wordBit_eq v (by omega)]
  have hcell : cellS.eval env = BitVec.ofNat 64 (bb + j) :=
    add_eval (E3.slot_load h1408) hbp
  have hgrow := growC_eval (E3.mem_load (o := 736) Hh.mem.mem.used) hul hcell ha32
  obtain ⟨hww, hff, hw0, hw8, hw16, hrsp1, hrbp1, hrbx1, hr151, hr131, hr141⟩ := w2109_leaf
  -- At the put's start (2130 or 2185).
  have key : ∀ st1 : MachineState, Match env w2109.S1 st1.data →
      ((st1.pc = Host.addrOf (k + putBD.iL) ∧ bb + j < s'.mem.used) ∨
        (st1.pc = Host.addrOf (k + putBD.iG) ∧ s'.mem.used ≤ bb + j)) →
      Eventually (step1 Host.exe) (fun st' ↦ AtLoop c k s L m x0 v bb nbits (j + 1) st' ∨
        EndAt c k s L m (putEach x0 bb nbits (bitOf v)) st') st1 := by
    rintro ⟨d1, pc1⟩ hm1 hi
    obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm1 hrsp1 hww hff
    have hreg : ∀ x e, w2109.S1.reg x = some e → reg d1 x = e.eval env := fun x e hx ↦ hm1.regs x e hx
    have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
    have hv : WordE d1.dmem (c.slot putBD.q) (bitOf v j) := by
      obtain ⟨_, e1, e2⟩ := bitOf_lanes v j
      refine ⟨?_, ?_, ?_⟩
      · have := Match.slotWord hm1 hb0 (o := 1024) (by decide) hw0
        rwa [hbit, E1.toNat_ofNat_lt (UInt64.toNat_lt _)] at this
      · have := Match.slotWord hm1 hb0 (o := 1032) (by decide) hw8
        rw [show putBD.q = 1024 from rfl, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          slot_add' c 1024 8, e1]; exact this
      · have := Match.slotWord hm1 hb0 (o := 1040) (by decide) hw16
        rw [show putBD.q = 1024 from rfl, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
          slot_add' c 1024 16, e2]; exact this
    have hrbx : reg d1 .rbx = BitVec.ofNat 64 (bb + j) := (hreg _ _ hrbx1).trans hcell
    have hr15 : reg d1 .r15 = BitVec.ofNat 64 (bb + j) :=
      (hreg _ _ hr151).trans (trunc_eval hcell ha32)
    have hr13 : reg d1 .r13 = c.ma := (hreg _ _ hr131).trans ((eval_ptr
      (c.env_base_fixed st.data [] [] (Host.addrOf (k + 8090)).toBitVec (j := 2) rfl) 0).trans
        (BitVec.add_zero _))
    have hr14 : reg d1 .r14 = BitVec.ofNat 64 (bitOf v j).c0.lane.toNat :=
      (hreg _ _ hr141).trans hbit
    have hrbpd : reg d1 .rbp = BitVec.ofNat 64 j := (hreg _ _ hrbp1).trans hbp
    have hPS : PutSt c true s L m putBD.rs d1 s' d1 :=
      ⟨hon0, hon1, Step.trans hon0 hon hstep hst1, kl.trans kl1,
        ⟨hr, hsame.1, hsame.2.1, hsame.2.2.1, hsame.2.2.2⟩, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    -- The slots the loop reads, kept by `w2109` and by the put.
    have keep1 : ∀ {o n w : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
        (w2109Lim.all (fun q ↦ if q.1 = 0 then decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)
          else decide (q.2.2 ≤ ((fixedSizes ++ ([] : List Region).map (·.2))[q.1]?).getD 0)) = true) →
        WordAt st.data.dmem (c.slot o) n w → WordAt d1.dmem (c.slot o) n w :=
      fun hle hn' hmiss hw ↦ hon.slot_kept hwf hm1 hww (by simp) hle hn' hmiss hw
    have k112 := keep1 (o := 112) (by decide) (by decide) (by decide) h112
    have k120 := keep1 (o := 120) (by decide) (by decide) (by decide) h120
    have k96 := keep1 (o := 96) (by decide) (by decide) (by decide) h96
    have k1408 := keep1 (o := 1408) (by decide) (by decide) (by decide) h1408
    have k720 := keep1 (o := 720) (by decide) (by decide) (by decide) h720
    have hstart : (⟨d1, pc1⟩ : MachineState) = ⟨d1, Host.addrOf (k + putBD.iL)⟩ ∨
        (⟨d1, pc1⟩ : MachineState) = ⟨d1, Host.addrOf (k + putBD.iG)⟩ := by
      rcases hi with ⟨h, -⟩ | ⟨h, -⟩
      · exact .inl (by simp only at h; rw [h])
      · exact .inr (by simp only at h; rw [h])
    have hput1 : ∀ {i : Nat}, (i = putBD.iL ∧ bb + j < s'.mem.used) ∨
        (i = putBD.iG ∧ s'.mem.used ≤ bb + j) →
        Eventually (step1 Host.exe) (PutPost c k true s L m putBD d1 s' (bb + j) (bitOf v j))
          ⟨d1, Host.addrOf (k + i)⟩ := fun hi' ↦
      hputc k hpl c hG hC hSp putBD true putBD_walks.toPutLookWalks s s' L m d1 hPS (bb + j)
        (bitOf v j) ha hr15 hrbx (fun _ ↦ hr13) hv hv hr14 (by rw [(bitOf_lanes v j).2.1]; rfl)
        (by rw [(bitOf_lanes v j).2.2]; rfl) _ (hi'.imp_right fun h ↦ ⟨h.1, h.2, putBD_walks⟩)
    have hrun : Eventually (step1 Host.exe) (PutPost c k true s L m putBD d1 s' (bb + j) (bitOf v j))
        ⟨d1, pc1⟩ := by
      rcases hi with ⟨h, hlt⟩ | ⟨h, hge⟩
      · simp only at h; rw [h]; exact hput1 (.inl ⟨rfl, hlt⟩)
      · simp only at h; rw [h]; exact hput1 (.inr ⟨rfl, hge⟩)
    refine hrun.bind fun st2 hpost ↦ ?_
    rcases hpost with hstop | ⟨hpc2, kl2, s'', eb, f, hon2, hstep2, herr, hfresh, hputE, hks, hes⟩ |
      ⟨hpc2, s'', hPS2, hputO, -⟩
    · exact .done _ (.inr (.inr (hstop.imp (And.imp_left fun ⟨f, he⟩ ↦ ⟨f, putEach_error_le x0 bb (bitOf v) (n := j + 1)
        (by rw [putEach_succ, hput]; exact he) (by omega)⟩))))
    · refine .done _ (.inr (.inl ⟨kl2, .inr ⟨hpc2, s'', eb, f, hon2, hstep2, herr, hfresh, ?_, hks,
        hes⟩⟩))
      refine putEach_error_le x0 bb (bitOf v) (n := j + 1) ?_ (by omega)
      rw [putEach_succ, hput]
      exact hputE
    · -- `.LBB484_356` (2161): `j + 1`, then the head or the hint loop.
      have hpc2' : st2.pc = Host.addrOf (k + 2161) := by rcases hpc2 with h | h <;> exact h
      have hon2 := hPS2.on
      have keep2 : ∀ {o n w : Nat}, o + 8 + n ≤ frameBytes → 0 < n → (o + n ≤ 144 ∨ 248 ≤ o) →
          WordAt d1.dmem (c.slot o) n w → WordAt st2.data.dmem (c.slot o) n w :=
        fun hle hn' ho hw ↦ wordAt_keep hw fun p hp ↦
          hPS2.frame p (E3.slot_above hnw hle hn' hp) (slot_off144 hnw hle hn' ho hp)
      have l112 := keep2 (by decide) (by decide) (by decide) k112
      have l120 := keep2 (by decide) (by decide) (by decide) k120
      have l96 := keep2 (by decide) (by decide) (by decide) k96
      have l1408 := keep2 (by decide) (by decide) (by decide) k1408
      have l720 := keep2 (by decide) (by decide) (by decide) k720
      have hbp2 : reg st2.data .rbp = BitVec.ofNat 64 j :=
        (hPS2.regs .rbp (by simp [putBD])).trans hrbpd
      set env2 := c.env st2.data [] [] 0 with henv2
      have hwf2 : env2.WFRo := hon2.env_wf (by simp) (by simp) (by simp)
      have hm2 : Match env2 sNone st2.data :=
        hon2.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
      have hnl : nbits < 2 ^ 64 := by omega
      have hcond := nextC_eval (env := env2) hbp2 (E3.slot_load l720) (by omega) hnl
      obtain ⟨hmem3, hrsp3, hrbp3⟩ := w2161_leaf
      have hstep3 : ∀ st3 : MachineState, Match env2 w2161.S0 st3.data →
          On c s'' L st3.data ∧ st3.data.dmem = st2.data.dmem ∧ Step c s s'' [] m st3.data ∧
            KeepsLocals c true m st3.data := fun st3 hm3 ↦ by
        obtain ⟨hd3, -, -, hon3⟩ := hon2.leaf_quiet hwf2 hm3 hmem3 hrsp3
        refine ⟨hon3, hd3, Step.trans hon0 hon2 hPS2.step (Step.of_fixed hon2
          (fun p hp ↦ by rw [hd3]; exact hp) (W := fun _ ↦ False) (fun p _ ↦ by rw [hd3])
          (fun _ hp ↦ hp.elim)), fun p hp ↦ by rw [hd3]; exact hPS2.keeps p hp⟩
      have hput2 : putEach x0 bb (j + 1) (bitOf v) = .ok s''.mem := by
        rw [putEach_succ, hput]; exact hputO
      obtain ⟨hr2, hks2, hes2, hrh2, hhk2⟩ := hPS2.same
      refine walk_then hpl w2161 hwf2 ⟨trivial, trivial, trivial⟩ hpc2' hm2
        ⟨fun st3 ⟨hm3, ⟨hc3, _⟩, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, ⟨hc3, _⟩, hpc3⟩ ↦ ?_, trivial⟩
      · obtain ⟨hon3, hd3, hst3, kl3⟩ := hstep3 st3 hm3
        have hne : nbits ≠ j + 1 := by
          have h' : ((SBool.cmp .eq .W64 (.load 0 728 8)
              (.bin .add .W64 (.reg .rbp) (.lit 1))).not).eval env2 = true := hc3
          rw [hcond] at h'
          simpa using h'
        refine .done _ (.inl ⟨hpc3, by omega, s'', hon3, hst3, kl3, hput2, hr2,
          ⟨hks2, hes2, hrh2, hhk2⟩, hd3 ▸ l112, hd3 ▸ l120, hd3 ▸ l96, hd3 ▸ l1408, hd3 ▸ l720, ?_⟩)
        rw [show reg st3.data .rbp = _ from hm3.regs .rbp _ hrbp3]
        exact add_eval (env := env2) (e1 := .reg .rbp) (e2 := .lit 1) hbp2 rfl
      · obtain ⟨hon3, -, hst3, kl3⟩ := hstep3 st3 hm3
        have he : nbits = j + 1 := by
          have h' : ((SBool.cmp .eq .W64 (.load 0 728 8)
              (.bin .add .W64 (.reg .rbp) (.lit 1))).not).eval env2 = false := hc3
          rw [hcond] at h'
          simpa using h'
        refine .done _ (.inr (.inl ⟨kl3, .inl ⟨hpc3, s'', hon3, hst3, ?_, hr2,
          ⟨hks2, hes2, hrh2, hhk2⟩⟩⟩))
        rw [he, hput2]
  refine walk_then hpl w2109 hwf ⟨rfl, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨_, ⟨hc, _⟩, _⟩ ↦ (E1.eq_dead hc hbp (n := 192) rfl (by omega) (by decide)).elim,
      fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ key st1 hm1 (.inr ⟨hpc1, by
        have h' : growC.eval env = true := hc1
        rw [hgrow] at h'
        simpa using h'⟩),
      fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ key st1 hm1 (.inl ⟨hpc1, by
        have h' : growC.eval env = false := hc1
        rw [hgrow] at h'
        simpa using h'⟩), trivial⟩


#guard_axioms body_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose
