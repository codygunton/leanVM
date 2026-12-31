module

public import ProverAsm.Witness.X64.BlockLanes.RoundIota
public import ProverAsm.Witness.X64.BlockLanes.Pieces
public import ProverAsm.Witness.X64.Tramp.Round.Spec
public meta import ProverAsm.Witness.X64.BlockLanes.RoundWalks
import all ProverAsm.Witness.X64.Tramp.Round.Spec
public import ProverAsm.Runtime.X64.CallRule

/-!
# A round of `block_lanes_into`'s loop

`blRound_spec`: `linear`'s contract (`LinearSpec`) gives `BlRoundSpec`, a round of
`block_lanes_into`'s loop (directives `460` to `590`). The round, from a state with `BlRoundPre`:

1. `bwA`: RDI the state (R13), RSI `u` (the frame's word `16`), the call of `positions::linear`,
   whose contract writes `u'`, the linear map of the state (`linear_wordBytes`), into `u`;
2. `bwB`: the slot's tag `0` (no slot), RAX the state plus 32, R12 the next round;
3. χ (`RoundChi`): the state's words χ of `u'`;
4. ι (`RoundIota`): the words of the positions whose bit of the round constant is set inverted.

Memory changes only in the state, `u` and the stack below the frame (`linear`'s stack and the
return address its call pushes). This is `run`'s `roundSpec` (`ProverAsm.Witness.X64.Tramp.Round.Spec`)
on this compilation's registers and frame.
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes ProverAsm.Witness.X64.Tramp.Round
open ProverAsm.Witness.X64.Tramp (bufOf BufIs stateBytes frameWord TableOff)
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Statement.Keccak (LinearSpec LinearPre LinearPost linearStack linearTables linearSym
  positionsBytes rcBytes rcLabel FrameDf Frame)
open ProverAsm.Statement (TablesAt TableAt BufAt ApartTables stackOf tableAlign)
open ProverAsm.Model.KeccakGkr.Witness (Buf linearB)
open LeanVM.Parameters (keccakRC)

public section

/-- The bytes of a frame word. -/
theorem bl_frame_bytes {m : MachineData} (hF : BlFrameOk m) {o : Nat} (ho : o + 8 ≤ blFrameBytes) :
    WordBytes m.dmem (rspOf m + BitVec.ofNat 64 o) (BitVec.ofNat 64 (frameWord m o)) :=
  wordBytes_wordOf fun i hi ↦ by
    rw [addr_add]
    exact hF.2.1 _ (by omega)

end

@[expose] public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- The bytes a round may change: the state, `u`, and the `blRoundStack` bytes below the frame. -/
def BW0 (st u f : BitVec 64) (p : BitVec 64) : Prop :=
  InRange st 102400 p ∨ InRange u 102400 p ∨ InRange (f - BitVec.ofNat 64 blRoundStack) blRoundStack p

/-- **After `linear`** (directive `466`), from a round's start `m`: `u` is `linearB` of the two, memory changed
only in `BW0`, the frame's bytes as at the start, RSP and the callee-saved registers kept but R14, the
round. -/
structure BAfterLinear (m d2 : MachineData) (st u : BitVec 64) : Prop where
  words : ∀ j < 12800, WordBytes d2.dmem (u + BitVec.ofNat 64 (8 * j))
    (linearB (bufOf m.dmem st) (bufOf m.dmem u) j).toBitVec
  same : SameOutside m.dmem d2.dmem (BW0 st u (rspOf m))
  kept : Kept m.dmem d2.dmem
  frame : ∀ o < 1248, d2.dmem.get? (rspOf m + BitVec.ofNat 64 o) =
    m.dmem.get? (rspOf m + BitVec.ofNat 64 o)
  rsp : rspOf d2 = rspOf m
  regs : ∀ r ∈ [Reg64.rbx, .rbp, .r15], reg d2 r = reg m r
  r13 : reg d2 .r13 = st
  r14 : reg d2 .r14 = reg m .r12
  df : d2.df = false

/-- What a round needs at its start (directive `460`), with or without a slot. -/
def BRoundIn (m : MachineData) (st u : BitVec 64) : Prop :=
  BlFrameOk m ∧ blRoundStack ≤ (rspOf m).toNat ∧
    Mapped m.dmem (rspOf m - BitVec.ofNat 64 blRoundStack) blRoundStack ∧
    BitVec.ofNat 64 (frameWord m 16) = u ∧ reg m .r13 = st ∧
    Mapped m.dmem st 102400 ∧ NoWrap st 102400 ∧ Mapped m.dmem u 102400 ∧ NoWrap u 102400 ∧
    Apart st 102400 u 102400 ∧
    (∀ p, BlFrameAndBelow m blRoundStack p → ¬ InRange st 102400 p ∧ ¬ InRange u 102400 p) ∧
    (∀ t ∈ linearTables, TableOff m.dmem t (fun p ↦
      InRange st 102400 p ∨ InRange u 102400 p ∨ BlFrameAndBelow m blRoundStack p)) ∧ m.df = false

end

public section

variable [Host] {k : Nat}

/-- **A round from χ on** (directive `517`): with `u` the linear map `U` of the state, memory changed since
the round's start `m` only in `BW0` and `X`, the state becomes `iota r` of χ of the two. -/
theorem blRound_tail (hp : Placed code k) {m d3 : MachineData} {st u : BitVec 64} {U : Buf}
    {X : BitVec 64 → Prop} (hr1 : 1 ≤ (reg m .r12).toNat) (hr24 : (reg m .r12).toNat ≤ 24)
    (hstM : Mapped m.dmem st 102400) (hstNw : NoWrap st 102400) (huNw : NoWrap u 102400)
    (hap : Apart st 102400 u 102400)
    (hrct : TableOff m.dmem (rcLabel, rcBytes) (fun p ↦ BW0 st u (rspOf m) p ∨ X p))
    (hs3 : SameOutside m.dmem d3.dmem (fun p ↦ BW0 st u (rspOf m) p ∨ X p))
    (hk3 : Kept m.dmem d3.dmem) (hhead : BHeadOk d3 st u U 0)
    (hU3 : ∀ j < 12800, WordBytes d3.dmem (u + BitVec.ofNat 64 (8 * j)) (U j).toBitVec)
    (h14 : reg d3 .r14 = reg m .r12) (h13 : reg d3 .r13 = st) (hdf3 : d3.df = false) :
    Eventually (step1 Host.exe) (fun s7 ↦ s7.pc = Host.addrOf (k + bRoundEnd) ∧
      reg s7.data .r14 = reg m .r12 ∧
      (∀ r, r ∉ bChiRegs → r ∉ iotaRegs → reg s7.data r = reg d3 r) ∧ s7.data.df = false ∧
      BufIs s7.data.dmem u 12800 U ∧
      BufIs s7.data.dmem st 12800 (ProverAsm.Model.KeccakGkr.Witness.iota (reg m .r12).toNat
        (ProverAsm.Model.KeccakGkr.Witness.chi U (bufOf m.dmem st))) ∧
      SameOutside m.dmem s7.data.dmem (fun p ↦ BW0 st u (rspOf m) p ∨ X p) ∧
      Kept m.dmem s7.data.dmem ∧ SameOutside d3.dmem s7.data.dmem (InRange st 102400))
      ⟨d3, Host.addrOf (k + bChiAt)⟩ := by
  /- 4. χ. -/
  refine (bHead_step hp hhead).bind fun s4 ⟨hpc4, hin4, hf4⟩ ↦ ?_
  obtain ⟨d4, pc4⟩ := s4
  simp only at hpc4
  subst hpc4
  refine (bChi_loop hp 1599 (by omega) hin4).bind fun s5 ⟨hpc5, hchi5, hf5⟩ ↦ ?_
  have hf35 := hf4.trans hf5
  obtain ⟨d5, pc5⟩ := s5
  simp only at hpc5
  subst hpc5
  /- 5. ι. -/
  have h14r : reg d5 .r14 = BitVec.ofNat 64 (reg m .r12).toNat := by
    rw [hf35.2.1 .r14 (by simp [bChiRegs]), h14, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine (bIota_entry hp hr24 h14r).bind fun s6 ⟨hpc6, hax6, hcx6, hmem6, hkeep6, hdf6⟩ ↦ ?_
  obtain ⟨d6, pc6⟩ := s6
  simp only at hpc6
  subst hpc6
  let C : Buf := ProverAsm.Model.KeccakGkr.Witness.chi U (bufOf m.dmem st)
  have hs6 : SameOutside m.dmem d6.dmem (fun p ↦ BW0 st u (rspOf m) p ∨ X p) := fun p hp' ↦ by
    rw [hmem6, hf35.1 p (fun h ↦ hp' (.inl (.inl h))), hs3 p hp']
  have hk6 : Kept m.dmem d6.dmem := fun p hp' ↦ by
    rw [hmem6]
    exact hf35.2.2.1 _ (hk3 p hp')
  have hkeep36 : ∀ r, r ∉ bChiRegs → r ∉ iotaRegs → reg d6 r = reg d3 r := fun r h1 h2 ↦
    (hkeep6 r h2).trans (hf35.2.1 r h1)
  -- The round constant.
  obtain ⟨hrby, hrnw, hral, hrnot⟩ := hrct
  have hrcl : rcBytes.length = 192 := by decide +kernel
  have hrAddr : rcWordAddr (reg m .r12).toNat =
      (Kraken.label! rcLabel).toBitVec + BitVec.ofNat 64 (8 * ((reg m .r12).toNat - 1)) := rfl
  have hrnw' : (Kraken.label! rcLabel).toBitVec.toNat + 192 ≤ 2 ^ 64 := by
    have := hrnw
    unfold NoWrap at this
    rwa [hrcl] at this
  have hrNw : NoWrap (rcWordAddr (reg m .r12).toNat) 8 := by
    unfold NoWrap
    rw [hrAddr, toNat_add_ofNat _ _ (by omega)]
    omega
  have hrcAddr : ∀ i, rcWordAddr (reg m .r12).toNat + BitVec.ofNat 64 i =
      (Kraken.label! rcLabel).toBitVec + BitVec.ofNat 64 (8 * ((reg m .r12).toNat - 1) + i) :=
    fun i ↦ by rw [hrAddr, addr_add]
  have hio : BIotaOk d6 st (reg m .r12).toNat 0 C := by
    refine ⟨by decide, hr1, hr24, hax6, hcx6, (hkeep6 .r14 (by simp [iotaRegs])).trans h14r,
      (hkeep36 .r13 (by simp [bChiRegs]) (by simp [iotaRegs])).trans h13, fun t ht ↦ ?_, hrNw, fun i hi ↦ hk6 _
          (hstM i hi), hstNw,
      apart_symm (apart_of_not_inRange (by decide) (by decide) hrNw hstNw fun i hi h ↦
        hrnot (8 * ((reg m .r12).toNat - 1) + i) (by rw [hrcl]; omega)
          (.inl (.inl (by rwa [hrcAddr] at h)))), fun j hj ↦ ?_⟩
    · have hi : 8 * ((reg m .r12).toNat - 1) + t < rcBytes.length := by rw [hrcl]; omega
      rw [hrcAddr, hs6 _ (hrnot _ hi), hrby _ hi]
      exact congrArg some (Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans
        (rcBytes_word (by omega) ht)))
    · have e : iotaPart (reg m .r12).toNat 0 C j = chiWord U j := by
        simp only [iotaPart, Nat.not_lt_zero, false_and, ↓reduceIte]
        exact chi_eq_chiWord _ _ hj
      rw [e]
      exact (hchi5.done j hj).congr fun t _ ↦ by rw [hmem6]
  refine (bIota_loop hp 64 (a := 0) (by omega) hio).mono fun s7 ⟨hpc7, hio7, hf7⟩ ↦ ⟨hpc7, ?_,
    fun r h1 h2 ↦ (hf7.2.1 r h2).trans (hkeep36 r h1 h2), ?_, fun j hj ↦ wordAt_of_wordBytes ?_,
    fun j hj ↦ wordAt_of_wordBytes ?_, fun p hp' ↦ (hf7.1 p fun h ↦ hp' (.inl (.inl h))).trans
      (hs6 p hp'), fun p hp' ↦ hf7.2.2.1 _ (hk6 p hp'),
    fun p hp' ↦ by rw [hf7.1 p hp', hmem6, hf35.1 p hp']⟩
  · rw [hio7.r14, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [hf7.2.2.2, hdf6, hf35.2.2.2]
    exact hdf3
  · refine (hU3 j hj).congr fun t ht ↦ ?_
    have hn : ¬ InRange st 102400 (u + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 t) := by
      rw [addr_add]
      exact not_inRange_apart hap hstNw huNw (by omega)
    rw [hf7.1 _ hn, hmem6, hf35.1 _ hn]
  · rw [← iotaPart_64]
    exact hio7.words j hj

/-- **To `linear`'s return**: from a round's start, `u` becomes the linear map of the state. -/
theorem blRound_head (hp : Placed code k) (hlin : LinearSpec) {m : MachineData} {st u : BitVec 64}
    (h : BRoundIn m st u) :
    Eventually (step1 Host.exe) (fun s2 ↦ s2.pc = Host.addrOf (k + bCallRet) ∧
      BAfterLinear m s2.data st u) ⟨m, Host.addrOf (k + 460)⟩ := by
  obtain ⟨hF, hBle, hBm, hu, h13, hstM, hstNw, huM, huNw, hap, hFB, hlt, hdf⟩ := h
  -- The frame `f`, the stack below it.
  have hrs : blRoundStack = 40992 := rfl
  have hls : linearStack = 40984 := rfl
  have hfb : blFrameBytes = 1248 := rfl
  have hFnw : (rspOf m).toNat + 1248 ≤ 2 ^ 64 := hF.2.2
  have hFge : 40992 ≤ (rspOf m).toNat := hBle
  have hBt : (rspOf m - BitVec.ofNat 64 blRoundStack).toNat = (rspOf m).toNat - 40992 :=
    toNat_sub_ofNat hBle
  have hf8 : (rspOf m - BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 8 := toNat_sub_ofNat (by omega)
  have hBnw : NoWrap (rspOf m - BitVec.ofNat 64 blRoundStack) blRoundStack := by
    unfold NoWrap; omega
  have hstNw' : st.toNat + 102400 ≤ 2 ^ 64 := hstNw
  have huNw' : u.toNat + 102400 ≤ 2 ^ 64 := huNw
  have hbelowFB : ∀ p, InRange (rspOf m - BitVec.ofNat 64 blRoundStack) blRoundStack p →
      BlFrameAndBelow m blRoundStack p := fun p hp' ↦
    inRange_mono hBnw (by unfold NoWrap; rw [hBt, hrs, hfb]; omega) (Nat.le_refl _)
      (by rw [hrs]; omega) hp'
  have hb8 : ∀ p, InRange (rspOf m - BitVec.ofNat 64 8) 8 p →
      InRange (rspOf m - BitVec.ofNat 64 blRoundStack) blRoundStack p := fun p hp' ↦
    inRange_mono (by unfold NoWrap; rw [hf8]; omega) hBnw (by rw [hBt, hf8]; omega)
      (by rw [hBt, hf8, hrs]; omega) hp'
  have hfrFB : ∀ o < 1248, BlFrameAndBelow m blRoundStack (rspOf m + BitVec.ofNat 64 o) := fun o ho ↦ by
    unfold BlFrameAndBelow
    rw [inRange_iff (by rw [hBt, hrs, hfb]; omega), hBt, toNat_add_ofNat _ _ (by omega), hfb, hrs]
    omega
  have hfrW : ∀ o < 1248, ¬ BW0 st u (rspOf m) (rspOf m + BitVec.ofNat 64 o) := fun o ho hw ↦ by
    obtain ⟨h1, h2⟩ := hFB _ (hfrFB o ho)
    rcases hw with h | h | h
    · exact h1 h
    · exact h2 h
    · rw [inRange_iff hBnw, hBt, toNat_add_ofNat _ _ (by omega)] at h
      omega
  have hstB : Apart st 102400 (rspOf m - BitVec.ofNat 64 blRoundStack) blRoundStack :=
    apart_symm (apart_of_not_inRange (by decide) (by decide) hBnw hstNw fun i hi h ↦
      (hFB _ (hbelowFB _ (inRange_off hBnw hi))).1 h)
  have huB : Apart u 102400 (rspOf m - BitVec.ofNat 64 blRoundStack) blRoundStack :=
    apart_symm (apart_of_not_inRange (by decide) (by decide) hBnw huNw fun i hi h ↦
      (hFB _ (hbelowFB _ (inRange_off hBnw hi))).2 h)
  /- 1. To the call of `linear`. -/
  let aEnv : Env := baT.env m [(rspOf m - BitVec.ofNat 64 8, 1256)]
    (fun j ↦ if j = 22 then st else u) (Host.addrOf (k + bCallRet)).toBitVec
  have hmapA : Mapped m.dmem (rspOf m - BitVec.ofNat 64 8) 1256 := fun i hi ↦ by
    by_cases hi8 : i < 8
    · rw [addr_eq (b := rspOf m - BitVec.ofNat 64 blRoundStack) (y := 40984 + i) (by omega) (by omega)]
      exact hBm _ (by rw [hrs]; omega)
    · rw [addr_eq (b := rspOf m) (y := i - 8) (by omega) (by omega)]
      exact hF.2.1 _ (by rw [hfb]; omega)
  have hwfA : aEnv.WFRo :=
    Tpl.wf_of (fun e he ↦ by
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨hmapA, show (rspOf m - BitVec.ofNat 64 8).toNat + 1256 ≤ 2 ^ 64 by omega⟩)
      fun _ _ _ _ _ _ _ hne hb hb' ↦ (one_region rfl hne hb hb').elim
  have hfw : ∀ {d : MachineData} (o : Nat), o + 8 ≤ blFrameBytes →
      (∀ i < 8, d.dmem.get? (rspOf m + BitVec.ofNat 64 (o + i)) =
        m.dmem.get? (rspOf m + BitVec.ofNat 64 (o + i))) → ∀ i < 8,
      d.dmem.get? (rspOf m - BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 + o + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 (frameWord m o)) i) := fun {d} o ho hs i hi ↦ by
    rw [Nat.add_assoc, below_addr, hs i hi, ← addr_add]
    exact bl_frame_bytes hF ho i hi
  have hmA : Match aEnv baT.S m := by
    refine Tpl.match_of (by simp [RegionsOk, baT]) (fun p hp ↦ ?_) (by simp [baT]) (by simp [baT])
      (by simp [baT]) (fun w hw i hi ↦ ?_) (by simp [baT])
    · simp only [baT, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show rspOf m = rspOf m - BitVec.ofNat 64 8 + BitVec.ofInt 64 8
        rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.sub_add_cancel]
      · exact h13
    · simp only [baT, List.mem_singleton] at hw
      subst hw
      exact (hfw 16 (by decide) (fun _ _ ↦ rfl) i hi).trans (by rw [hu]; rfl)
  obtain ⟨hAsp, hAdi, hAsi, hA14, hA13, hAkeep, hAw⟩ := bwA_facts
  refine walk_then hp bwA hwfA ⟨rfl, trivial⟩ rfl hmA ⟨fun s ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hsA : SameOutside m.dmem s.data.dmem (InRange (rspOf m - BitVec.ofNat 64 8) 8) :=
    (hm.sameOutside_within hwfA hAw).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
      simp only [List.mem_singleton] at hq
      subst hq
      simp only [aEnv, Tpl.env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      rw [inRange_iff (by omega)]
      omega
  have hkA : Kept m.dmem s.data.dmem := hm.kept_ro hwfA
  have hkeepA : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r15], reg s.data r = reg m r := fun r hr ↦
    Match.reg_eq hmA hm (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> rfl) (hAkeep r hr)
  have hspA : rspOf s.data = rspOf m - BitVec.ofNat 64 8 := by
    refine (hm.regs .rsp _ hAsp).trans ?_
    show rspOf m - BitVec.ofNat 64 8 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hdiA : reg s.data .rdi = st := hm.regs .rdi _ hAdi
  have hsiA : reg s.data .rsi = u := hm.regs .rsi _ hAsi
  have h14A : reg s.data .r14 = reg m .r12 := hm.regs .r14 _ hA14
  have h13A : reg s.data .r13 = st := hm.regs .r13 _ hA13
  have hdfA : s.data.df = false := hm.df.trans hdf
  -- `linear`'s precondition.
  have hstk : stackOf s.data linearStack = rspOf m - BitVec.ofNat 64 blRoundStack := by
    unfold stackOf
    rw [hspA, BitVec.sub_sub, ← BitVec.ofNat_add]
    rfl
  have hpreL : LinearPre s.data := by
    simp only [LinearPre, hdiA, hsiA, show positionsBytes = 102400 from rfl]
    refine ⟨hdfA, ⟨by rw [hspA, hf8]; show 40984 ≤ _; omega, by rw [hspA, hf8]; omega, ?_⟩,
      fun t ht ↦ ?_, ⟨fun i hi ↦ hkA _ (hstM i hi), hstNw, by rw [hstk]; exact hstB⟩,
      ⟨fun i hi ↦ hkA _ (huM i hi), huNw, by rw [hstk]; exact huB⟩, apart_symm hap,
      fun t ht ↦ ?_⟩
    · rw [show rspOf s.data - BitVec.ofNat 64 linearStack = stackOf s.data linearStack from rfl, hstk]
      exact fun i hi ↦ hkA _ (hBm i (by unfold blRoundStack; omega))
    · obtain ⟨hby, hnw, hal, hnot⟩ := hlt t ht
      have hpos := linearTables_pos t ht
      refine ⟨⟨fun i hi ↦ (hsA _ fun h ↦ hnot i hi (.inr (.inr (hbelowFB _ (hb8 _ h))))).trans
        (hby i hi), hal⟩, fun i hi ↦ ?_, hnw, ?_⟩
      · rw [hsA _ fun h ↦ hnot i hi (.inr (.inr (hbelowFB _ (hb8 _ h)))), hby i hi]
        rfl
      · rw [hstk]
        exact apart_of_not_inRange hpos (by decide) hnw hBnw fun i hi h ↦
          hnot i hi (.inr (.inr (hbelowFB _ h)))
    · obtain ⟨-, hnw, -, hnot⟩ := hlt t ht
      exact apart_symm (apart_of_not_inRange (linearTables_pos t ht) (by decide) hnw huNw
        fun i hi h ↦ hnot i hi (.inr (.inl h)))
  /- 2. `linear`: `u` the linear map of the state. -/
  let U : Buf := linearB (bufOf m.dmem st) (bufOf m.dmem u)
  have hbufSt : ∀ j < 12800, bufOf m.dmem st j = bufOf s.data.dmem st j := fun j hj ↦ by
    unfold bufOf
    rw [ProverAsm.Runtime.wordOf_congr fun i hi ↦ (hsA _ fun h ↦ ?_).symm]
    rw [addr_add] at h
    exact (hFB _ (hbelowFB _ (hb8 _ h))).1 (inRange_off hstNw (by omega))
  refine (Spec.apply hlin (s := s) hpc.1 hpreL).mono fun s2 ⟨hpc2, hsp2, hpost⟩ ↦ ?_
  simp only [LinearPost, FrameDf, Frame, hdiA, hsiA, show positionsBytes = 102400 from rfl] at hpost
  obtain ⟨hby2, ⟨hs2', hsv2⟩, hdf2⟩ := hpost
  have hU2 : ∀ j < 12800, WordBytes s2.data.dmem (u + BitVec.ofNat 64 (8 * j)) (U j).toBitVec :=
    fun j hj ↦ linear_wordBytes (fun i hi ↦ hkA _ (hstM i hi)) hby2 hbufSt _ hj
  have hs2 : SameOutside m.dmem s2.data.dmem (BW0 st u (rspOf m)) :=
    (hsA.trans hs2').mono fun p h ↦ by
      rcases h with h | h | h
      · exact .inr (.inr (hb8 _ h))
      · exact .inr (.inl h)
      · rw [hstk] at h
        exact .inr (.inr (inRange_mono (n := linearStack) (by unfold NoWrap at hBnw ⊢; omega) hBnw
          (Nat.le_refl _) (by rw [hrs]; show _ + 40984 ≤ _; omega) h))
  have hk2 : Kept m.dmem s2.data.dmem := fun p hp' ↦ hsv2.2 _ (hkA p hp')
  have hsv : ∀ r, calleeSaved r = true → reg s2.data r = reg s.data r := hsv2.1
  have hsp2' : rspOf s2.data = rspOf m := by
    rw [hsp2, hspA, BitVec.sub_add_cancel]
  have hpc2' : s2.pc = Host.addrOf (k + bCallRet) := hpc2.trans hpc.2
  have hframe2 : ∀ o < 1248, s2.data.dmem.get? (rspOf m + BitVec.ofNat 64 o) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 o) := fun o ho ↦ hs2 _ (hfrW o ho)
  refine ⟨hpc2', hU2, hs2, hk2, hframe2, hsp2', fun r hr ↦ ?_, (hsv .r13 rfl).trans h13A,
    (hsv .r14 rfl).trans h14A, hdf2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact (hsv .rbx rfl).trans (hkeepA .rbx (by simp))
  · exact (hsv .rbp rfl).trans (hkeepA .rbp (by simp))
  · exact (hsv .r15 rfl).trans (hkeepA .r15 (by simp))

omit [Host] in
/-- **At χ's head** (directive `517`) from `linear`'s return: RAX the state plus `32`, RCX `u + 32`, RDX the
lane `0`; the state's bytes data memory, `u`'s words `U`. -/
theorem bHead0 {d3 : MachineData} {st u : BitVec 64} {U : Buf} (hstM : Mapped d3.dmem st 102400)
    (hstNw : NoWrap st 102400) (huNw : NoWrap u 102400) (hap : Apart st 102400 u 102400)
    (hU : ∀ j < 12800, WordBytes d3.dmem (u + BitVec.ofNat 64 (8 * j)) (U j).toBitVec)
    (hax : reg d3 .rax = st + 32#64) (hcx : reg d3 .rcx = u + 32#64) (hdx : reg d3 .rdx = 0#64)
    (h15 : reg d3 .r15 = u + 32#64) : BHeadOk d3 st u U 0 :=
  ⟨by decide, hax, hcx, hdx, h15, hstM, hstNw, huNw, hap, hU, fun j hj ↦ absurd hj (by omega)⟩

/-- **A round** of `block_lanes_into`'s loop without a slot: `linear`'s contract gives the round's. -/
public theorem blRound_spec (hp : Placed code k) (hlin : LinearSpec) : BlRoundSpec k := by
  intro m hpre
  simp only [BlRoundPre, blPtr, stateBytes] at hpre
  generalize hst : BitVec.ofNat 64 (frameWord m 8) = st at hpre
  generalize hu : BitVec.ofNat 64 (frameWord m 16) = u at hpre
  obtain ⟨hF, hBle, hBm, hr1, hr24, h64, h120, h13, h15, hstM, hstNw, huM, huNw, hap, hFB, hlt,
    hrct, hdf⟩ := hpre
  have hF' := hF
  unfold BlFrameOk NoWrap blFrameBytes at hF'
  have hrs : blRoundStack = 40992 := rfl
  have hfb : blFrameBytes = 1248 := rfl
  have hf8 : (rspOf m - BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 8 := toNat_sub_ofNat (by omega)
  have hBt : (rspOf m - BitVec.ofNat 64 blRoundStack).toNat = (rspOf m).toNat - 40992 :=
    toNat_sub_ofNat hBle
  refine (blRound_head hp hlin ⟨hF, hBle, hBm, hu, h13, hstM, hstNw, huM, huNw, hap, hFB, hlt,
    (ProverAsm.Runtime.CallRule.df hdf)⟩).bind fun s2 ⟨hpc2, h2⟩ ↦ ?_
  have hmapA : Mapped m.dmem (rspOf m - BitVec.ofNat 64 8) 1256 := fun i hi ↦ by
    by_cases hi8 : i < 8
    · rw [addr_eq (b := rspOf m - BitVec.ofNat 64 blRoundStack) (y := 40984 + i) (by omega) (by omega)]
      exact hBm _ (by rw [hrs]; omega)
    · rw [addr_eq (b := rspOf m) (y := i - 8) (by omega) (by omega)]
      exact hF.2.1 _ (by rw [hfb]; omega)
  have hfw : ∀ {d : MachineData} (o : Nat), o + 8 ≤ blFrameBytes →
      (∀ i < 8, d.dmem.get? (rspOf m + BitVec.ofNat 64 (o + i)) =
        m.dmem.get? (rspOf m + BitVec.ofNat 64 (o + i))) → ∀ i < 8,
      d.dmem.get? (rspOf m - BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 + o + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 (frameWord m o)) i) := fun {d} o ho hs i hi ↦ by
    rw [Nat.add_assoc, below_addr, hs i hi, ← addr_add]
    exact bl_frame_bytes hF ho i hi
  /- 3. To χ's lane loop: no slot, RAX the state plus 32, R12 the next round. -/
  let bEnv : Env := bbT.env s2.data [(rspOf m - BitVec.ofNat 64 8, 1256)] fun _ ↦ st + 32#64
  have hwfB : bEnv.WFRo :=
    Tpl.wf_of (fun e he ↦ by
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨fun i hi ↦ h2.kept _ (hmapA i hi),
          show (rspOf m - BitVec.ofNat 64 8).toNat + 1256 ≤ 2 ^ 64 by omega⟩)
      fun _ _ _ _ _ _ _ hne hb hb' ↦ (one_region rfl hne hb hb').elim
  have hmB : Match bEnv bbT.S s2.data := by
    refine Tpl.match_of (by simp [RegionsOk, bbT]) (fun p hp ↦ ?_) (by simp [bbT])
      (by simp [bbT]) (by simp [bbT]) (fun w hw i hi ↦ ?_) (by simp [bbT])
    · simp only [bbT, List.mem_singleton] at hp
      subst hp
      show rspOf s2.data = rspOf m - BitVec.ofNat 64 8 + BitVec.ofInt 64 8
      rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.sub_add_cancel, h2.rsp]
    · simp only [bbT, List.mem_cons, List.not_mem_nil, or_false] at hw
      have hi8 : i < 8 := by rcases hw with rfl | rfl <;> exact hi
      have hs : ∀ o, o + 8 ≤ 1248 → ∀ i < 8, s2.data.dmem.get? (rspOf m + BitVec.ofNat 64 (o + i)) =
          m.dmem.get? (rspOf m + BitVec.ofNat 64 (o + i)) := fun o ho i hi ↦ h2.frame _ (by omega)
      rcases hw with rfl | rfl
      · exact (hfw 64 (by decide) (hs 64 (by decide)) i hi8).trans (by rw [h64]; rfl)
      · refine (hfw 120 (by decide) (hs 120 (by decide)) i hi8).trans ?_
        rw [h120, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rfl
  obtain ⟨hBax, hB12, hBcx, hBdx, hBsp, hBkeep, hBmem⟩ := bwB_facts
  obtain ⟨d2, pc2⟩ := s2
  simp only at hpc2
  subst hpc2
  refine walk_then hp bwB hwfB ⟨trivial, trivial⟩ rfl hmB ⟨fun s3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  have hsame3 : ∀ p, s3.data.dmem.get? p = d2.dmem.get? p := fun p ↦
    hm3.sameOutside_within hwfB (lim := []) (by simp [writesWithin, hBmem]) p (by simp)
  have hkeepB : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], reg s3.data r = reg d2 r := fun r hr ↦
    Match.reg_eq hmB hm3 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl) (hBkeep r hr)
  have hsp3 : rspOf s3.data = rspOf m := by
    refine (Match.reg_eq hmB hm3 rfl hBsp).trans h2.rsp
  have h15m : reg d2 .r15 = reg m .r15 := h2.regs .r15 (by simp)
  have h12_3 : reg s3.data .r12 = reg m .r12 + 1#64 := by
    refine (hm3.regs .r12 _ hB12).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    exact congrArg (· + _) h2.r14
  have h15_3 : reg s3.data .r15 = u + 32#64 := ((hkeepB .r15 (by simp)).trans h15m).trans h15
  have hs3 : SameOutside m.dmem s3.data.dmem (fun p ↦ BW0 st u (rspOf m) p ∨ False) := fun p hp' ↦
    (hsame3 p).trans (h2.same p fun h ↦ hp' (.inl h))
  have hk3 : Kept m.dmem s3.data.dmem := fun p hp' ↦ by rw [hsame3]; exact h2.kept p hp'
  have hU3 : ∀ j < 12800, WordBytes s3.data.dmem (u + BitVec.ofNat 64 (8 * j))
      (linearB (bufOf m.dmem st) (bufOf m.dmem u) j).toBitVec :=
    fun j hj ↦ (h2.words j hj).congr fun t _ ↦ hsame3 _
  have hhead := bHead0 (fun i hi ↦ hk3 _ (hstM i hi)) hstNw huNw hap hU3 (hm3.regs .rax _ hBax)
    ((hm3.regs .rcx _ hBcx).trans (h15m.trans h15)) (hm3.regs .rdx _ hBdx) h15_3
  have hbelow : ∀ p, InRange (rspOf m - BitVec.ofNat 64 blRoundStack) blRoundStack p →
      BlFrameAndBelow m blRoundStack p := fun p hp' ↦
    inRange_mono (by unfold NoWrap; omega) (by unfold NoWrap; rw [hBt, hrs, hfb]; omega) (Nat.le_refl _)
      (by rw [hrs]; omega) hp'
  obtain ⟨d3, pc3⟩ := s3
  simp only [Stop.Ok] at hpc3
  subst hpc3
  obtain ⟨hrby, hrnw, hral, hrnot⟩ := hrct
  refine (blRound_tail hp (X := fun _ ↦ False) hr1 hr24 hstM hstNw huNw hap ⟨hrby, hrnw, hral,
    fun i hi hw ↦ hrnot i hi ?_⟩ hs3 hk3 hhead hU3 ((hkeepB .r14 (by simp)).trans h2.r14)
    ((hkeepB .r13 (by simp)).trans h2.r13) (hm3.df.trans h2.df)).mono
    fun s7 ⟨hpc7, h14', hkeep, hdf7, hbu, hbs, hs7, hk7, _⟩ ↦ ⟨hpc7, ?_⟩
  · rcases hw with (h | h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hbelow _ h))
    · exact h.elim
  have keep : ∀ r ∈ [Reg64.rsp, .rbp, .rbx, .r12, .r13, .r15], reg s7.data r = reg d3 r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    refine hkeep r ?_ ?_ <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [bChiRegs, iotaRegs]
  simp only [BlRoundPost, blPtr, hst, hu]
  refine ⟨(keep .rsp (by simp)).trans hsp3, ?_, ?_, ?_, ?_, h14', (keep .r12 (by simp)).trans h12_3,
    hdf7, hbu, hbs, hs7.mono fun p h ↦ h.elim id False.elim, hk7⟩
  · exact ((keep .rbp (by simp)).trans (hkeepB .rbp (by simp))).trans (h2.regs .rbp (by simp))
  · exact ((keep .rbx (by simp)).trans (hkeepB .rbx (by simp))).trans (h2.regs .rbx (by simp))
  · exact (((keep .r13 (by simp)).trans (hkeepB .r13 (by simp))).trans h2.r13).trans h13.symm
  · exact ((keep .r15 (by simp)).trans (hkeepB .r15 (by simp))).trans h15m

end

end ProverAsm.Witness.X64.BlockLanes.Into
