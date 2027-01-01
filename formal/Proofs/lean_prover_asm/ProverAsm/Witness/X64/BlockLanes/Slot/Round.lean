module

public import ProverAsm.Witness.X64.BlockLanes.RoundSpec
public import ProverAsm.Witness.X64.BlockLanes.Slot.RoundCopy
public meta import ProverAsm.Witness.X64.BlockLanes.RoundWalks
public meta import ProverAsm.Witness.X64.BlockLanes.Slot.RoundWalks

/-!
# A round of `block_lanes_into`'s loop with a slot

`slotRound_spec`: under the contracts of `linear` and `memcpy`, a round with a slot (directives `460` to
`590`) does what a round without one does (`blRound_spec`) and stores the round's `u` in the slot at `D`:

1. `blRound_head`: `linear` writes `u`;
2. `bwT`: the slot's tag `1`, to the copy (`468`);
3. `roundCopy_spec`: `u`'s 102400 bytes to `D`, to directive `509`;
4. `bwU`: RBX (`depth`) and R13 (the state) loaded back, RAX the state plus `32`, R12 the next round;
5. `blRound_tail`: χ and ι.
-/

namespace ProverAsm.Witness.X64.BlockLanes.Slot

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes ProverAsm.Witness.X64.Tramp.Round
open ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp (bufOf BufIs stateBytes frameWord TableOff)
open ProverAsm.Witness.X64.BlockLanes.Into
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Statement.Keccak (LinearSpec linearStack rcBytes rcLabel)
open ProverAsm.Model.KeccakGkr.Witness (Buf linearB)

@[expose] public section

/-- After `linear`: the frame, the slot's tag `1`. -/
def btT : Tpl where
  sizes := [1256]
  ro := [0]
  regs := [(.rsp, .ptr 0 8)]
  known := [⟨0, 72, 8, .lit 1⟩]

/-- After the copy: the frame's words `0` (`depth`), `8` (the state) and `120` (the state plus `32`). -/
def buT : Tpl where
  sizes := [1256]
  ro := [0]
  regs := [(.rsp, .ptr 0 8)]
  known := [⟨0, 8, 8, .var 25⟩, ⟨0, 16, 8, .var 26⟩, ⟨0, 128, 8, .var 24⟩]

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk bwT := run code jt [rcAt] bCallRet btT.S

sym_walk bwU := run code jt [bChiAt] rc2Ret buT.S

theorem bwT_facts : (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], bwT.S0.reg r = some (.reg r)) ∧
    bwT.S0.reg .rsp = some (.ptr 0 8) ∧ bwT.S0.mem = [] := by
  decide +kernel

theorem bwU_facts : bwU.S0.reg .rax = some (.var 24) ∧
    bwU.S0.reg .r12 = some (.bin .add .W64 (.reg .r14) (.lit 1)) ∧
    bwU.S0.reg .rcx = some (.reg .r15) ∧ bwU.S0.reg .rdx = some (.lit 0) ∧
    bwU.S0.reg .rsp = some (.ptr 0 8) ∧ bwU.S0.reg .rbx = some (.var 25) ∧
    bwU.S0.reg .r13 = some (.var 26) ∧
    (∀ r ∈ [Reg64.rbp, .r14, .r15], bwU.S0.reg r = some (.reg r)) ∧ bwU.S0.mem = [] := by
  decide +kernel

end

@[expose] public section

/-- What a round with a slot writes: a round's bytes (`BW0`), the slot's round `D`, `memcpy`'s stack below
the frame and the frame's words `80` to `104`. -/
def SRoundW (S : Nat) (st u f D : BitVec 64) (p : BitVec 64) : Prop := BW0 st u f p ∨ RcW S f D p

section
variable [Kraken.Labels]

/-- **A round's start with a slot** (directive `460`), round `r`: `BlRoundPre`'s facts with the tag `1`, and the
copy's: the frame's words it reads, the destination `D`, apart from what the round reads and writes,
`memcpy`'s stack below the frame and its GOT slot. -/
structure SRoundOk (S : Nat) (m : MachineData) (st u base D : BitVec 64) (stride r : Nat) : Prop where
  inp : BRoundIn m st u
  r12 : (reg m .r12).toNat = r
  r1 : 1 ≤ r
  r24 : r ≤ 24
  f0 : BitVec.ofNat 64 (frameWord m 0) = reg m .rbx
  f8 : BitVec.ofNat 64 (frameWord m 8) = st
  f64 : frameWord m 64 = 1
  f120 : BitVec.ofNat 64 (frameWord m 120) = st + 32#64
  r15 : reg m .r15 = u + 32#64
  big : blRoundStack ≤ S + 8
  stack : S + 8 ≤ (rspOf m).toNat
  below : Mapped m.dmem (rspOf m - BitVec.ofNat 64 (S + 8)) (S + 1256)
  f16w : WordAt m.dmem (rspOf m + 16#64) 8 u.toNat
  f32w : WordAt m.dmem (rspOf m + 32#64) 8 base.toNat
  f48w : WordAt m.dmem (rspOf m + 48#64) 8 stride
  f128w : WordAt m.dmem (rspOf m + 128#64) 8 (D + 63#64).toNat
  f160w : WordAt m.dmem (rspOf m + 160#64) 8 (u - D).toNat
  hD : D = base + BitVec.ofNat 64 r * BitVec.ofNat 64 stride * 8#64
  dstM : Mapped m.dmem D 102400
  dstNW : NoWrap D 102400
  frameD : Apart (rspOf m - BitVec.ofNat 64 (S + 8)) (S + 1256) D 102400
  frameU : Apart (rspOf m - BitVec.ofNat 64 (S + 8)) (S + 1256) u 102400
  frameS : Apart (rspOf m - BitVec.ofNat 64 (S + 8)) (S + 1256) st 102400
  dU : Apart D 102400 u 102400
  dS : Apart D 102400 st 102400
  got : GotAt m (S + 8) [(rspOf m, 1248), (D, 102400), (st, 102400), (u, 102400)] ["memcpy"]
  rc : TableOff m.dmem (rcLabel, rcBytes) (SRoundW S st u (rspOf m) D)

/-- **After a round with a slot** (directive `590`): `BlRoundPost`'s facts, and `D`'s words are the new
`u`'s. -/
structure SRoundPost (S : Nat) (m m' : MachineData) (st u D : BitVec 64) : Prop where
  rsp : rspOf m' = rspOf m
  regs : ∀ r ∈ [Reg64.rbp, .rbx, .r13, .r15], reg m' r = reg m r
  r14 : reg m' .r14 = reg m .r12
  r12 : reg m' .r12 = reg m .r12 + 1#64
  df : m'.df = false
  hu : BufIs m'.dmem u 12800 (linearB (bufOf m.dmem st) (bufOf m.dmem u))
  hst : BufIs m'.dmem st 12800 (ProverAsm.Model.KeccakGkr.Witness.iota (reg m .r12).toNat
    (ProverAsm.Model.KeccakGkr.Witness.chi (linearB (bufOf m.dmem st) (bufOf m.dmem u))
      (bufOf m.dmem st)))
  slot : BufIs m'.dmem D 12800 (linearB (bufOf m.dmem st) (bufOf m.dmem u))
  same : SameOutside m.dmem m'.dmem (SRoundW S st u (rspOf m) D)
  kept : Kept m.dmem m'.dmem

end

end

public section

variable [Host] {k : Nat}

/-- **A round with a slot.** -/
theorem slotRound_spec {rt : Runtime} (hp : Placed code k) (hlin : LinearSpec) {S : Nat} (hcpy : MemcpySpec rt S)
    {m : MachineData} {st u base D : BitVec 64} {stride r : Nat} (h : SRoundOk S m st u base D stride r)
    (hdat : rt.DataOk (SRoundW S st u (rspOf m) D) m.dmem) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + bRoundEnd) ∧
      SRoundPost S m s.data st u D) ⟨m, Host.addrOf (k + 460)⟩ := by
  obtain ⟨hF, hBle, hBm, hu, h13, hstM, hstNw, huM, huNw, hap, hFB, hlt, hdf⟩ := id h.inp
  have hF' := hF
  unfold BlFrameOk NoWrap blFrameBytes at hF'
  have hrs : blRoundStack = 40992 := rfl
  have hbig := h.big
  have hstack := h.stack
  have hstNw' : st.toNat + 102400 ≤ 2 ^ 64 := hstNw
  have huNw' : u.toNat + 102400 ≤ 2 ^ 64 := huNw
  have hdNw' : D.toNat + 102400 ≤ 2 ^ 64 := h.dstNW
  have hf8 : (rspOf m - BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 8 := toNat_sub_ofNat (by omega)
  have hBt : (rspOf m - BitVec.ofNat 64 blRoundStack).toNat = (rspOf m).toNat - 40992 :=
    toNat_sub_ofNat hBle
  have hSt : (rspOf m - BitVec.ofNat 64 (S + 8)).toNat = (rspOf m).toNat - (S + 8) :=
    toNat_sub_ofNat hstack
  have hfD := h.frameD
  have hfU := h.frameU
  have hfS := h.frameS
  have hdU := h.dU
  have hdS := h.dS
  unfold Apart at hfD hfU hfS hdU hdS
  rw [hSt] at hfD hfU hfS
  -- the frame's region, mapped
  have hmapA : Mapped m.dmem (rspOf m - BitVec.ofNat 64 8) 1256 := fun i hi ↦ by
    rw [addr_eq (b := rspOf m - BitVec.ofNat 64 (S + 8)) (y := S + i) (by omega) (by omega)]
    exact h.below _ (by omega)
  have hrc := h.rc
  refine (blRound_head hp hlin h.inp).bind fun s2 ⟨hpc2, h2⟩ ↦ ?_
  obtain ⟨d2, pc2⟩ := s2
  simp only at hpc2
  subst hpc2
  have h2 : BAfterLinear m d2 st u := h2
  have hfw : ∀ {d : MachineData} (o : Nat), o + 8 ≤ blFrameBytes →
      (∀ i < 8, d.dmem.get? (rspOf m + BitVec.ofNat 64 (o + i)) =
        m.dmem.get? (rspOf m + BitVec.ofNat 64 (o + i))) → ∀ i < 8,
      d.dmem.get? (rspOf m - BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 + o + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 (frameWord m o)) i) := fun {d} o ho hs i hi ↦ by
    rw [Nat.add_assoc, below_addr, hs i hi, ← addr_add]
    exact bl_frame_bytes hF ho i hi
  /- To the copy: the tag `1`. -/
  let tEnv : Env := btT.env d2 [(rspOf m - BitVec.ofNat 64 8, 1256)] fun _ ↦ 0
  have hwfT : tEnv.WFRo :=
    Tpl.wf_of (fun e he ↦ by
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨fun i hi ↦ h2.kept _ (hmapA i hi),
          show (rspOf m - BitVec.ofNat 64 8).toNat + 1256 ≤ 2 ^ 64 by omega⟩)
      fun _ _ _ _ _ _ _ hne hb hb' ↦ (one_region rfl hne hb hb').elim
  have hsp8 : ∀ {d : MachineData}, rspOf d = rspOf m →
      rspOf d = rspOf m - BitVec.ofNat 64 8 + BitVec.ofInt 64 8 := fun h ↦ by
    rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.sub_add_cancel, h]
  have hmT : Match tEnv btT.S d2 := by
    refine Tpl.match_of (by simp [RegionsOk, btT]) (fun p hp ↦ ?_) (by simp [btT])
      (by simp [btT]) (by simp [btT]) (fun w hw i hi ↦ ?_) (by simp [btT])
    · simp only [btT, List.mem_singleton] at hp
      subst hp
      exact hsp8 h2.rsp
    · simp only [btT, List.mem_singleton] at hw
      subst hw
      exact (hfw 64 (by decide) (fun i hi ↦ h2.frame _ (by omega)) i hi).trans (by rw [h.f64]; rfl)
  obtain ⟨hTkeep, hTsp, hTmem⟩ := bwT_facts
  refine walk_then hp bwT hwfT ⟨trivial, trivial⟩ rfl hmT ⟨fun s3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  have hsame3 : s3.data.dmem = d2.dmem := hm3.dmem_eq_ro hwfT hTmem
  have hk3 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg s3.data r = reg d2 r :=
    fun r hr ↦ hm3.regs _ _ (hTkeep r hr)
  have hsp3 : rspOf s3.data = rspOf m := (Match.reg_eq hmT hm3 rfl hTsp).trans h2.rsp
  have h14_3 : reg s3.data .r14 = reg m .r12 := (hk3 .r14 (by simp)).trans h2.r14
  obtain ⟨d3, pc3⟩ := s3
  simp only [Stop.Ok] at hpc3
  subst hpc3
  /- The copy. -/
  have hword : ∀ {o v : Nat}, o + 8 ≤ 1248 → WordAt m.dmem (rspOf m + BitVec.ofNat 64 o) 8 v →
      WordAt d3.dmem (rspOf m + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [hsame3, addr_add]
    exact h2.frame _ (by omega)
  have gotB : ∀ i < 8, ¬ BW0 st u (rspOf m) (gotAddr "memcpy" + BitVec.ofNat 64 i) := by
    obtain ⟨-, hnw, hst', hars⟩ := h.got.1 "memcpy" (List.mem_singleton_self _)
    have a1 := hars (st, 102400) (by simp)
    have a2 := hars (u, 102400) (by simp)
    unfold NoWrap at hnw
    unfold Apart at hst' a1 a2
    rw [hSt] at hst'
    simp only at a1 a2
    intro i hi hw
    have e : (gotAddr "memcpy" + BitVec.ofNat 64 i).toNat = (gotAddr "memcpy").toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    rcases hw with hw | hw | hw
    · rw [inRange_iff hstNw', e] at hw; omega
    · rw [inRange_iff huNw', e] at hw; omega
    · rw [inRange_iff (by rw [hBt, hrs]; omega), hBt, hrs, e] at hw; omega
  have hcopy : RcOk S d3 (rspOf m) u base D stride r := by
    refine ⟨hsp3, hstack, by omega, fun i hi ↦ by rw [hsame3]; exact h2.kept _ (h.below i hi), ?_,
      hword (by decide) h.f16w, hword (by decide) h.f32w, hword (by decide) h.f48w,
      hword (by decide) h.f128w, hword (by decide) h.f160w, h.hD,
      fun i hi ↦ by rw [hsame3]; exact h2.kept _ (h.dstM i hi), hdNw',
      fun i hi ↦ by rw [hsame3]; exact h2.kept _ (huM i hi), huNw', h.frameD, h.frameU, h.dU, ?_, ?_⟩
    · rw [show d3.regs.get64 .r14 = reg d3 .r14 from rfl, h14_3, ← h.r12, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    · refine ⟨fun l hl ↦ ?_, by simp⟩
      obtain ⟨-, hnw, hst', hars⟩ := h.got.1 l hl
      refine ⟨?_, hnw, by rw [hsp3]; exact hst', fun a ha ↦ hars a ?_⟩
      · rw [hsame3]
        exact h.got.bytes_sameOutside (m' := d2) h2.same (fun l hl ↦ by
          rw [List.mem_singleton.mp hl]; exact gotB) l hl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
        rcases ha with rfl | rfl <;> simp
    · exact hm3.df.trans h2.df
  refine (roundCopy_spec hp hcpy hcopy (by omega) (dataOk_sub hdat (fun p hp' ↦ by rw [hsame3, h2.same p fun h ↦ hp' (.inl h)]) fun _ ↦ .inr)).bind fun s4 ⟨hpc4, h4⟩ ↦ ?_
  obtain ⟨d4, pc4⟩ := s4
  simp only at hpc4
  subst hpc4
  have h4 : RcPost S d3 d4 (rspOf m) u D := h4
  have hs4 : SameOutside m.dmem d4.dmem (SRoundW S st u (rspOf m) D) := fun p hp' ↦ by
    rw [h4.same p fun h ↦ hp' (.inr h), hsame3, h2.same p fun h ↦ hp' (.inl h)]
  have hk4 : Kept m.dmem d4.dmem := fun p hp' ↦ h4.kept p (by rw [hsame3]; exact h2.kept p hp')
  -- the frame's bytes off the words `80` to `104`
  have hframe4 : ∀ o < 1248, o < 80 ∨ 104 ≤ o → d4.dmem.get? (rspOf m + BitVec.ofNat 64 o) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 o) := fun o ho ho' ↦ by
    have e : (rspOf m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat + o := toNat_add_ofNat _ _ (by omega)
    have e80 : (rspOf m + 80#64).toNat = (rspOf m).toNat + 80 := toNat_add_ofNat _ 80 (by omega)
    rw [h4.same _ ?_, hsame3, h2.frame o ho]
    rintro (hw | hw | hw)
    · rw [inRange_iff hdNw', e] at hw; omega
    · rw [inRange_iff (by rw [hSt]; omega), hSt, e] at hw; omega
    · rw [inRange_iff (by rw [e80]; omega), e80, e] at hw; omega
  /- To χ's head. -/
  let uEnv : Env := buT.env d4 [(rspOf m - BitVec.ofNat 64 8, 1256)]
    fun j ↦ if j = 24 then st + 32#64 else if j = 25 then reg m .rbx else st
  have hwfU : uEnv.WFRo :=
    Tpl.wf_of (fun e he ↦ by
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨fun i hi ↦ hk4 _ (hmapA i hi),
          show (rspOf m - BitVec.ofNat 64 8).toNat + 1256 ≤ 2 ^ 64 by omega⟩)
      fun _ _ _ _ _ _ _ hne hb hb' ↦ (one_region rfl hne hb hb').elim
  have hmU : Match uEnv buT.S d4 := by
    refine Tpl.match_of (by simp [RegionsOk, buT]) (fun p hp ↦ ?_) (by simp [buT])
      (by simp [buT]) (by simp [buT]) (fun w hw i hi ↦ ?_) (by simp [buT])
    · simp only [buT, List.mem_singleton] at hp
      subst hp
      exact hsp8 h4.rsp
    · simp only [buT, List.mem_cons, List.not_mem_nil, or_false] at hw
      have hi8 : i < 8 := by rcases hw with rfl | rfl | rfl <;> exact hi
      rcases hw with rfl | rfl | rfl
      · exact (hfw 0 (by decide) (fun i hi ↦ hframe4 _ (by omega) (by omega)) i hi8).trans
          (by rw [h.f0]; rfl)
      · exact (hfw 8 (by decide) (fun i hi ↦ hframe4 _ (by omega) (by omega)) i hi8).trans
          (by rw [h.f8]; rfl)
      · exact (hfw 120 (by decide) (fun i hi ↦ hframe4 _ (by omega) (by omega)) i hi8).trans
          (by rw [h.f120]; rfl)
  obtain ⟨hUax, hU12, hUcx, hUdx, hUsp, hUbx, hU13, hUkeep, hUmem⟩ := bwU_facts
  refine walk_then hp bwU hwfU ⟨trivial, trivial⟩ rfl hmU ⟨fun s5 ⟨hm5, _, hpc5⟩ ↦ ?_, trivial⟩
  have hsame5 : s5.data.dmem = d4.dmem := hm5.dmem_eq_ro hwfU hUmem
  have hk5 : ∀ r ∈ [Reg64.rbp, .r14, .r15], reg s5.data r = reg d4 r :=
    fun r hr ↦ hm5.regs _ _ (hUkeep r hr)
  have h14_4 : reg d4 .r14 = reg m .r12 := h4.r14.trans h14_3
  have h15_5 : reg s5.data .r15 = u + 32#64 :=
    ((((hk5 .r15 (by simp)).trans h4.r15).trans (hk3 .r15 (by simp))).trans
      (h2.regs .r15 (by simp))).trans h.r15
  have hrbp5 : reg s5.data .rbp = reg m .rbp :=
    (((hk5 .rbp (by simp)).trans h4.rbp).trans (hk3 .rbp (by simp))).trans (h2.regs .rbp (by simp))
  have h12_5 : reg s5.data .r12 = reg m .r12 + 1#64 := by
    refine (hm5.regs .r12 _ hU12).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    exact congrArg (· + _) h14_4
  have hsp5 : rspOf s5.data = rspOf m := (Match.reg_eq hmU hm5 rfl hUsp).trans h4.rsp
  have hbx5 : reg s5.data .rbx = reg m .rbx := hm5.regs .rbx _ hUbx
  have h13_5 : reg s5.data .r13 = st := hm5.regs .r13 _ hU13
  -- `u`'s bytes are not the copy's
  have huW : ∀ i < 102400, ¬ RcW S (rspOf m) D (u + BitVec.ofNat 64 i) := fun i hi hw ↦ by
    have e : (u + BitVec.ofNat 64 i).toNat = u.toNat + i := toNat_add_ofNat _ _ (by omega)
    have e80 : (rspOf m + 80#64).toNat = (rspOf m).toNat + 80 := toNat_add_ofNat _ 80 (by omega)
    rcases hw with hw | hw | hw
    · rw [inRange_iff hdNw', e] at hw; omega
    · rw [inRange_iff (by rw [hSt]; omega), hSt, e] at hw; omega
    · rw [inRange_iff (by rw [e80]; omega), e80, e] at hw; omega
  have hU5 : ∀ j < 12800, WordBytes s5.data.dmem (u + BitVec.ofNat 64 (8 * j))
      (linearB (bufOf m.dmem st) (bufOf m.dmem u) j).toBitVec := fun j hj ↦
    (h2.words j hj).congr fun t ht ↦ by
      rw [hsame5, addr_add, h4.same _ (huW _ (by omega)), hsame3]
  have hD5 : ∀ j < 12800, WordBytes s5.data.dmem (D + BitVec.ofNat 64 (8 * j))
      (linearB (bufOf m.dmem st) (bufOf m.dmem u) j).toBitVec := fun j hj t ht ↦ by
    have := h2.words j hj t ht
    rw [addr_add] at this ⊢
    rw [hsame5, h4.copied _ (by omega), hsame3]
    exact this
  have hs5 : SameOutside m.dmem s5.data.dmem
      (fun p ↦ BW0 st u (rspOf m) p ∨ RcW S (rspOf m) D p) := by rw [hsame5]; exact hs4
  have hk5' : Kept m.dmem s5.data.dmem := by rw [hsame5]; exact hk4
  have hhead := bHead0 (fun i hi ↦ hk5' _ (hstM i hi)) hstNw huNw hap hU5 (hm5.regs .rax _ hUax)
    ((hm5.regs .rcx _ hUcx).trans (((hk5 .r15 (by simp)).symm.trans h15_5))) (hm5.regs .rdx _ hUdx)
    h15_5
  have h14_5 : reg s5.data .r14 = reg m .r12 := (hk5 .r14 (by simp)).trans h14_4
  have hdf5 : s5.data.df = false := hm5.df.trans h4.df
  obtain ⟨d5, pc5⟩ := s5
  simp only [Stop.Ok] at hpc5
  subst hpc5
  refine (blRound_tail hp (X := RcW S (rspOf m) D) (by rw [h.r12]; exact h.r1) (by rw [h.r12]; exact h.r24)
    hstM hstNw huNw hap hrc hs5 hk5' hhead hU5 h14_5 h13_5 hdf5).mono
    fun s7 ⟨hpc7, h14', hkeep, hdf7, hbu, hbs, hs7, hk7, hst7⟩ ↦ ⟨hpc7, ?_⟩
  have keep : ∀ r ∈ [Reg64.rsp, .rbp, .rbx, .r12, .r13, .r15], reg s7.data r = reg d5 r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    refine hkeep r ?_ ?_ <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [bChiRegs, iotaRegs]
  refine ⟨(keep .rsp (by simp)).trans hsp5, fun r hr ↦ ?_, h14', (keep .r12 (by simp)).trans h12_5,
    hdf7, hbu, hbs, fun j hj ↦ wordAt_of_wordBytes ((hD5 j hj).congr fun t ht ↦ hst7 _ ?_), hs7, hk7⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (keep .rbp (by simp)).trans hrbp5
    · exact (keep .rbx (by simp)).trans hbx5
    · exact ((keep .r13 (by simp)).trans h13_5).trans h13.symm
    · exact ((keep .r15 (by simp)).trans h15_5).trans h.r15.symm
  · rw [addr_add]
    exact not_inRange_apart (apart_symm h.dS) hstNw h.dstNW (by omega)

end

end ProverAsm.Witness.X64.BlockLanes.Slot
