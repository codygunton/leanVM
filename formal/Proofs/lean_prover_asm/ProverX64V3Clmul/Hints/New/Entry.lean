module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.New.Copy
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `GPow::new`'s entry and the powers' loop

- `Regs`: the callee-saved registers along the run: `out` in RBX, `upto` in R14, the stride's block
  in R15, RBP, R12 and R13 the entry's.
- `AtTail`: at `b25`, the stride's block `p` holding `1`, the 64 powers at RSP `768`.
- `entry_step`: `b0` (the pushes, `malloc(8)`), `b1` (its test: `handle_alloc_error` on `0`), `b2`
  (`1` stored, the loop's constants), the loop: `AtTail`, or a stop.
-/

namespace ProverX64V3Clmul.Hints.NewProof

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.GPowNew ProverAsm.FieldE
open ProverX64V3Clmul.Hints.ExtendProof (add_off inRange_elim not_inRange_of_apart apart_of_pred
  wordAt_write load_word align_eval)
open ProverX64V3Clmul.Hints (ConstByte)

@[expose] public section

variable [Host]

/-- The callee-saved registers along the run, the stride's block `p`. -/
structure Regs (c : NCall) (p : BitVec 64) (d : MachineData) : Prop where
  rbx : reg d .rbx = c.out
  r14 : reg d .r14 = reg c.m0 .rsi
  r15 : reg d .r15 = p
  keep : ∀ r ∈ [Reg64.rbp, .r12, .r13], reg d r = reg c.m0 r

/-- The power `g^j`'s word in the frame. -/
abbrev powW (c : NCall) (j : Nat) : BitVec 64 := c.base + BitVec.ofNat 64 (776 + 8 * j)


/-- **At `b25`**: the stride's block `p` holding `1`, the 64 powers. -/
structure AtTail (k : Nat) (c : NCall) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b25Offset)
  rsp : rspOf st.data = c.base + 8#64
  df : st.data.df = false
  carry : ∃ σ p, NCarry c σ [(p, 8)] st.data ∧ Regs c p st.data ∧ WordAt st.data.dmem p 8 1 ∧
    ∀ j < 64, WordAt st.data.dmem (powW c j) 8 (g ^ j).lane.toNat

end

public section

variable [Host]

omit [Host] in
/-- `Handed` for more gifts. -/
theorem handed_mono {S : Nat} {σ σ' : RtState} {G G' : BitVec 64 → Prop} {m m' : MachineData}
    {p : BitVec 64} {n : Nat} (h : Handed S σ σ' G m m' p n) (hG : ∀ q, G q → G' q) :
    Handed S σ σ' G' m m' p n :=
  ⟨h.1, h.2.1, fun i hi ↦ ⟨(h.2.2 i hi).1.imp_right (Or.imp_right (hG _)), (h.2.2 i hi).2⟩⟩

omit [Host] in
/-- The callee-saved registers across a call. -/
theorem Regs.call {c : NCall} {p : BitVec 64} {d d' : MachineData} (h : Regs c p d)
    (hs : ∀ r, calleeSaved r = true → d'.regs.get64 r = d.regs.get64 r) : Regs c p d' :=
  ⟨(hs .rbx rfl).trans h.rbx, (hs .r14 rfl).trans h.r14, (hs .r15 rfl).trans h.r15,
    fun r hr ↦ by
      rw [← h.keep r hr]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact hs _ rfl⟩

omit [Host] in
/-- The callee-saved registers across a block that keeps them. -/
theorem Regs.blk {c : NCall} {p : BitVec 64} {d d' : MachineData} (h : Regs c p d)
    (hs : ∀ r ∈ [Reg64.rbx, .r14, .r15, .rbp, .r12, .r13], reg d' r = reg d r) : Regs c p d' :=
  ⟨(hs .rbx (by simp)).trans h.rbx, (hs .r14 (by simp)).trans h.r14, (hs .r15 (by simp)).trans h.r15,
    fun r hr ↦ by
      rw [← h.keep r hr]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact hs _ (by simp)⟩

end

/-! ## The entry -/

public section

variable [Host] {k : Nat} {c : NCall}

/-- The frame's environment at a state `d`: region 0 the frame. -/
abbrev frEnv (c : NCall) (d : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(c.base, 1320)] (fun _ ↦ 0) ret

theorem frEnv_wf (C : NCtx c) {σ : RtState} {B : List Region} {d : MachineData}
    (cr : NCarry c σ B d) (ret : BitVec 64) : (frEnv c d ret).WF := by
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq
  refine Env.wf_of ⟨⟨fun i hi ↦ cr.stk_mapped C ?_, ?_⟩, trivial⟩ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
  · show scratchRet c.m0 c.N (c.base + BitVec.ofNat 64 i)
    have hi' : i < 1320 := hi
    rw [C.stk_iff, toNat_add_of_lt (by omega)]; omega
  · show c.base.toNat + 1320 ≤ 2 ^ 64; omega

theorem frEnv_match {d : MachineData} (hr : rspOf d = c.base + 8#64) (ret : BitVec 64) :
    Match (frEnv c d ret) frS d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans (by simp [Sym.eval, Env.base_ofMachine_eq]), trivial⟩
    trivial trivial trivial

omit [Host] in
theorem lookup_mem : lookupLabel ∈ lookupLabels := by simp [lookupLabels, lookupLabel]

omit [Host] in
theorem malloc_rt : ("malloc" : Label) ∈ runtimeSyms := by decide

/-- **From the entry to `b25`**, or a stop. -/
theorem entry_step (hp : Placed code k) (C : NCtx c)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b0Offset)) (hst : st.data = c.m0) :
    Eventually c.run.tr (fun st' ↦ AllocAbort st' ∨ AtTail k c st') st := by
  obtain ⟨st0, pc0⟩ := st
  simp only at hpc hst
  subst hst hpc
  have hT := C.T; have htop := C.top; have hb := C.base_toNat
  have := c.N_eq; have := c.S_eq
  have hs := ProverX64V3Clmul.Runtime.StackOk.mono C.rtpre.1 (S' := gpowNewFrame)
    (by simp only [gpowNewFrame]; omega)
  have hgm := C.rtpre.2.2.2.2.1
  obtain ⟨hgmap, hgnw, -⟩ := hgm.1 "malloc" malloc_rt
  have aGot : Apart c.base 1320 (gotAddr "malloc") 8 :=
    apart_of_notIn (by decide) (by decide) (frame_noWrap hs) fun i hi hin ↦
      C.rtpre.2.2.2.2.2 "malloc" malloc_rt i hi (by
        obtain ⟨he, hj⟩ := IndexNewProof.eq_add_of_inRange hin
        rw [he, C.stk_iff, toNat_add_of_lt (by unfold NoWrap at hgnw; omega)]
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hgnw; omega)] at hin
        unfold NoWrap at hgnw
        omega)
  -- `b0`: the pushes, `malloc(8)`.
  let ret0 := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  let env0 := Env.ofMachine c.m0 [(c.base, 1320), (gotAddr "malloc", 8)] (fun _ ↦ 0) ret0
  have hwf0 : env0.WF := Env.wf_of ⟨⟨fun i hi ↦ hs.2.2 i hi, frame_noWrap hs⟩, ⟨hgmap.1, hgnw⟩, trivial⟩
    (.cons (fun e he ↦ by rw [List.mem_singleton] at he; subst he; exact aGot)
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  have hm0 : Match env0 entS c.m0 := by
    have hb0 := match_ofMachine (m := c.m0) (regions := [(c.base, 1320), (gotAddr "malloc", 8)])
      (vars := fun _ ↦ 0) (ret := ret0) (sregions := [1320, 8]) (known := [(.rsp, .ptr 0 1312)])
      (labels := []) (bounds := []) (aliases := [(.label "malloc@GOTPCREL", 1, 0)])
      ⟨rfl, rfl, trivial⟩
      ⟨by
        show rspOf c.m0 = stackBelow c.m0 gpowNewFrame + BitVec.ofInt 64 ((1312 : Nat) : Int)
        rw [BitVec.ofInt_natCast, show (BitVec.ofNat 64 1312 : BitVec 64) = BitVec.ofNat 64 (1312 + 0)
          from rfl, frame_add, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hb0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "malloc")
    intro i hi
    simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
      using IndexNewProof.got_byte hgm malloc_rt hi
  refine run_blkRo C.ok.toOk [1] (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) q0_ro hwf0 rfl
    (.cons C.frIn (.cons (C.ok.has_got malloc_rt (by decide) (by decide)) .nil))
    (fun _ _ ↦ rfl) rfl hm0 fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [q0_exit] at hpc1
  obtain ⟨hrsp1, hrdi1, hrbx1, hr141, hkr1⟩ := q0_regs
  have ersp1 : rspOf st1.data = c.base := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs _ _ hrsp1]; exact BitVec.add_zero _
  have hk1 : Kept c.m0.dmem st1.data.dmem := hm1.kept hwf0
  have hso1 : SameOutside c.m0.dmem st1.data.dmem (InRange c.base 1312) := by
    intro q hq
    refine hm1.get?_mem0 hwf0 fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [q0_mem] at hw
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> cases hbs <;> simp only at h1 h2 <;> omega
  have hW1 : ∀ q, InRange c.base 1312 q → scratch c.m0 c.N q := fun q hq ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb] at hq
    rw [C.scr_iff]
    omega
  have hfr1 := (Frame.of_writes C.rtpre hk1 hso1 fun q hq ↦
    ExtendProof.scratchRet_of_scratch (hW1 q hq)).mono (W' := Wn c) (G' := fun _ ↦ False)
    (fun q hq ↦ .inl (hW1 q hq)) fun _ h ↦ h
  have cr1 : NCarry c c.σ0 [] st1.data := by
    refine ⟨hfr1, fun x hx ↦ ?_, fun j hj ↦ hso1 _ ?_, fun _ h ↦ absurd h List.not_mem_nil, C.disj0,
      fun b ↦ by simp, fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil,
      holeKept_of_writes C.rtpre hso1 fun q hq ↦ ExtendProof.scratchRet_of_scratch (hW1 q hq)⟩
    · have hx' : x.1 + 8 ≤ 1320 := by
        simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      have := wordAt_write hm1 (r := 0) (o := x.1) rfl hx' (q0_saves x hx)
      exact this
    · rw [show rspOf c.m0 + BitVec.ofNat 64 j = c.base + BitVec.ofNat 64 (1312 + j) from
        (frame_add (m0 := c.m0) 1312 j).symm, ProverX64V3Clmul.Runtime.inRange_iff (by omega),
        toNat_add_of_lt (by omega)]
      omega
  have hrg1 : ∀ r ∈ [Reg64.rbp, .r12, .r13], reg st1.data r = reg c.m0 r := fun r hr ↦
    hm1.regs _ _ (hkr1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto))
  have erbx1 : reg st1.data .rbx = c.out := hm1.regs _ _ hrbx1
  have er141 : reg st1.data .r14 = reg c.m0 .rsi := hm1.regs _ _ hr141
  have erdi1 : (reg st1.data .rdi).toNat = 8 := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm1.regs _ _ hrdi1]; rfl
  -- `malloc(8)`.
  refine Cfg.call_thenR hpc1 (C.ok.malloc _ C.budgetS c.σ0) ⟨⟨cr1.rtPre C ersp1, by rw [erdi1]; decide, (by call_rule hdf1.trans C.df0)⟩,
    C.onStk ersp1 (Nat.le_refl _)⟩
    fun st2 hpc2 hrsp2 ⟨⟨σ1, hal⟩, hdf2⟩ ↦ ?_
  rw [erdi1] at hal
  obtain ⟨hpost1, hres, hhk1⟩ := hal
  have hsv1 := hpost1.1.1
  have ersp2 : rspOf st2.data = c.base + 8#64 := by rw [hrsp2, ersp1]
  -- `b1`: `malloc`'s result.
  let env1 := Env.ofMachine st2.data [] (fun _ ↦ 0) 0
  have hwf1 : env1.WF := Env.wf_of trivial .nil
  have hm2 : Match env1 (init []) st2.data := match_ofMachine trivial trivial trivial trivial trivial
  refine run_blk C.ok.toOk (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) q1.run hwf1 .nil
    (fun _ h ↦ by rw [q1_exit] at h; cases h) (by rw [hpc2, Nat.add_assoc, b0_next]) hm2
    fun st3 hm3 hpc3 hdf3 ↦ ?_
  rw [q1_exit] at hpc3
  simp only [PcOk] at hpc3
  rw [show (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env1 =
    (reg st2.data .rax == 0) from IndexNewProof.raxZero_eval _ _ _ _] at hpc3
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf1 q1_mem
  have er3 : ∀ r, reg st3.data r = reg st2.data r := fun r ↦ hm3.regs _ _ (q1_regs r (mem_allRegs r))
  rcases hres with h0 | ⟨hne, hh1, -, hlive1⟩
  · -- `malloc` failed: `handle_alloc_error`.
    replace hpc3 : st3.pc = Host.addrOf (k + b32Offset) := by
      simp only [h0.1, beq_self_eq_true, ↓reduceIte] at hpc3
      rw [hpc3, hp.label label_34_at, label_34_eq]
    have cr3 : NCarry c σ1 [] st3.data := by
      have := cr1.call (P := []) (O := []) (N := []) (Q := []) C ersp1 hpost1 (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) rfl
        (fun _ h ↦ absurd h List.not_mem_nil) (fun b ↦ by rw [h0.2.1]; simp)
        (.inl rfl) .nil (fun _ h ↦ absurd h List.not_mem_nil) hhk1
      exact this.write C (fun q h ↦ by rw [hd3]; exact h) (fun q _ ↦ by rw [hd3])
    refine run_blk C.ok.toOk (b32_in_code.trans hp.1 (List.cons_ne_nil _ _)) q32.run (frEnv_wf C cr3 _) (.cons C.frIn .nil)
      (fun _ _ ↦ rfl) hpc3 (frEnv_match ((er3 .rsp).trans ersp2) _)
      fun st4 _ hpc4 _ ↦ .done _ (.inl ?_)
    rw [q32_exit] at hpc4
    exact .of_alloc hpc4.1 h0.2.2
  -- `malloc` succeeded: the stride's block `p`.
  set p := reg st2.data .rax with hpdef
  replace hpc3 : st3.pc = Host.addrOf (k + b2Offset) := by
    simp only [beq_iff_eq, hne, ↓reduceIte] at hpc3
    rw [hpc3, Nat.add_assoc, b1_next]
  have hl1 : (p, 8) ∈ σ1.live := hlive1 ▸ List.mem_cons_self
  have cr2 : NCarry c σ1 [(p, 8)] st2.data := by
    have := cr1.call (P := []) (O := []) (N := [(p, 8)]) (Q := []) C ersp1 hpost1 (fun _ h ↦ h.elim)
      (fun _ h ↦ h.elim) rfl
      (fun b hb ↦ by
        rw [List.mem_singleton] at hb; subst hb
        exact ⟨hl1, hh1.1, hh1.2.1⟩)
      (fun b ↦ by rw [hlive1]; simp [or_comm])
      (.inr fun b hb ↦ by
        rw [List.mem_singleton] at hb; subst hb
        exact handed_mono hh1 fun _ h ↦ h.elim)
      (List.pairwise_singleton _ _) (fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; show 0 < 8; decide)
      hhk1
    simpa using this
  have cr3 : NCarry c σ1 [(p, 8)] st3.data := cr2.write C (fun q h ↦ by rw [hd3]; exact h)
    (fun q _ ↦ by rw [hd3])
  -- `b2`: `1` stored, the loop's constants.
  set la := addrOf lookupLabel with hla
  have hlk : BytesAt st3.data.dmem la Field.Inv.spillBytes := cr3.lookup C lookup_mem
  obtain ⟨-, hl16, hlnw, -, -⟩ := C.consts.1 lookupLabel lookup_mem
  have hlnw' := hlnw
  unfold NoWrap at hlnw'
  have hoff := cr3.constsOff C (o := 0) (n := 1320) (by decide) (by decide) (L := [(p, 8)])
    (fun b hb ↦ hb)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hoff
  have alb : Apart la 16 c.base 1320 := (hoff _ List.mem_cons_self).1 lookupLabel lookup_mem
  have alp : Apart la 16 p 8 := (hoff _ (List.mem_cons_of_mem _ List.mem_cons_self)).1 lookupLabel
    lookup_mem
  have hpl := cr3.live _ List.mem_cons_self
  have abp : Apart c.base 1320 p 8 := by
    have h := cr3.blk_stk (b := (p, 8)) List.mem_cons_self
    unfold Apart at h ⊢
    rw [C.stk_toNat, show (stackRegion c.m0 c.N).2 = c.N + 8 from rfl] at h
    dsimp only at h
    omega
  have hrsp3 : rspOf st3.data = c.base + 8#64 := (er3 .rsp).trans ersp2
  have hrax3 : reg st3.data .rax = p := er3 .rax
  let env2 := Env.ofMachine st3.data [(la, 16), (c.base, 1320), (p, 8)] (fun _ ↦ 0) 0
  have hwf2 : env2.WF := by
    refine Env.wf_of ⟨⟨fun j hj ↦ ?_, hlnw⟩, ⟨fun i hi ↦ cr3.stk_mapped C ?_, ?_⟩, ⟨hpl.2.1, hpl.2.2⟩,
      trivial⟩ (.cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)))
    · show (st3.data.dmem.get? (la + BitVec.ofNat 64 j)).isSome = true
      rw [hlk j (by simpa [Field.Inv.spillBytes] using hj)]; rfl
    · show scratchRet c.m0 c.N (c.base + BitVec.ofNat 64 i)
      have hi' : i < 1320 := hi
      rw [C.stk_iff, toNat_add_of_lt (by omega)]; omega
    · show c.base.toNat + 1320 ≤ 2 ^ 64; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact alb
      · exact alp
    · rw [List.mem_singleton] at he; subst he; exact abp
  have hm3' : Match env2 setS st3.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨hrsp3.trans (by simp [Sym.eval, Env.base_ofMachine_eq]),
        hrax3.trans (by simp [Sym.eval, Env.base_ofMachine_eq]), trivial⟩
      ⟨rfl, trivial⟩ ⟨align_eval hl16, trivial⟩ trivial
  refine run_blkRo C.ok.toOk [0] (b2_in_code.trans hp.1 (List.cons_ne_nil _ _)) q2_ro hwf2 rfl
    (.cons (.of_rd (by decide) fun i hi ↦ C.rd _ (.inl ⟨_, lookup_mem, inRange_off0 hi⟩) _)
      (.cons C.frIn (.cons (cr3.blkIn C List.mem_cons_self) .nil)))
    (fun _ h ↦ by rw [q2_exit] at h; cases h) hpc3 hm3' fun st4 hm4 hpc4 hdf4 ↦ ?_
  rw [q2_exit] at hpc4
  obtain ⟨hrsp4, hrax4, hr154, hkr4⟩ := q2_regs
  have hso4 : SameOutside st3.data.dmem st4.data.dmem (fun q ↦ InLoc c q ∨ InRegions [(p, 8)] q) := by
    intro q hq
    refine hm4.get?_mem0 hwf2 fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [q2_mem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hbs <;> simp only at h1 h2
    · left
      rw [C.inLoc_iff]
      omega
    · right
      refine ⟨_, List.mem_cons_self, ?_⟩
      have hpnw : p.toNat + 8 ≤ 2 ^ 64 := hpl.2.2
      rw [ProverX64V3Clmul.Runtime.inRange_iff hpnw]
      omega
  have cr4 : NCarry c σ1 [(p, 8)] st4.data := cr3.write C (hm4.kept hwf2) hso4
  have hw1 : WordAt st4.data.dmem p 8 1 := by
    have := wordAt_write hm4 (r := 2) (o := 0) rfl (by decide) q2_w1
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hw0 : WordAt st4.data.dmem (c.base + BitVec.ofNat 64 776) 8 1 :=
    wordAt_write hm4 (r := 1) (o := 776) rfl (by decide) q2_w0
  have hdf4' : st4.data.df = false := hdf4.trans (hdf3.trans hdf2)
  have e4 : ∀ r ∈ [Reg64.rbx, .r14, .rbp, .r12, .r13], reg st4.data r = reg st1.data r := fun r hr ↦ by
    rw [show reg st4.data r = _ from hm4.regs _ _ (hkr4 r hr)]
    show reg st3.data r = _
    rw [er3 r]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact hsv1 _ rfl
  have rg4 : Regs c p st4.data :=
    ⟨(e4 .rbx (by simp)).trans erbx1, (e4 .r14 (by simp)).trans er141,
      (hm4.regs _ _ hr154).trans (BitVec.add_zero _),
      fun r hr ↦ (e4 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)).trans (hrg1 r hr)⟩
  -- The loop.
  let L : LC := ⟨c.run, c.base + 8#64, la, st4.data⟩
  have hB8 : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_of_lt (by omega)
  have hL : L.Ok := by
    refine ⟨C.ok.toOk, fun i hi _ ↦ C.rd _ (.inl ⟨_, lookup_mem, inRange_off0 hi⟩) _, fun j hj ↦ ?_, rfl, by show (c.base + 8#64).toNat + 1280 ≤ 2 ^ 64; omega, fun j hj ↦ cr4.stk_mapped C ?_,
      cr4.lookup C lookup_mem, hl16, hlnw', ?_⟩
    · show c.run.Mine (c.base + 8#64 + BitVec.ofNat 64 (768 + j))
      refine C.ok.stk_mine (C.stk _ ?_)
      rw [C.stk_iff, toNat_add_of_lt (by omega), hB8]; omega
    · show scratchRet c.m0 c.N (c.base + 8#64 + BitVec.ofNat 64 (768 + j))
      rw [C.stk_iff, toNat_add_of_lt (by omega), hB8]; omega
    · show la.toNat + 16 ≤ (c.base + 8#64).toNat + 768 ∨ (c.base + 8#64).toNat + 1280 ≤ la.toNat
      unfold Apart at alb
      omega
  have hA : LoopAt k L b5Offset 1 (kOf (reg st4.data .rcx)) st4 := by
    refine ⟨hpc4.trans (by rw [hp.label label_2_at, label_2_eq]), by decide,
      (hm4.regs _ _ hrsp4).trans rfl, hm4.regs _ _ hrax4, rfl,
      fun _ _ ↦ rfl, vok_of (env0 := env2) rfl hlk fun q hq ↦ hm4.vregs _ _ (q2_vregs q hq), hdf4',
      fun _ h ↦ h, fun _ _ ↦ rfl, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    rw [show powA L 0 = c.base + BitVec.ofNat 64 776 by
      show c.base + 8#64 + BitVec.ofNat 64 (768 + 8 * 0) = _
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_off]]
    exact hw0
  refine (loop hp hL _ 1 _ st4 rfl hA).bindR fun st5 h5 ↦ .done _ (.inr ?_)
  have hsame5 : ∀ q, ¬ InPows L q → st5.data.dmem.get? q = st4.data.dmem.get? q := h5.same
  refine ⟨h5.pc, h5.rsp, h5.df, σ1, p,
    cr4.write C h5.kept fun q hq ↦ hsame5 q fun ⟨h1, h2⟩ ↦ hq (.inl (by
      rw [C.inLoc_iff]; change (c.base + 8#64).toNat + 768 ≤ q.toNat at h1
      change q.toNat < (c.base + 8#64).toNat + 1280 at h2
      omega)),
    rg4.blk fun r hr ↦ h5.regs r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto),
    hw1.of_agree fun i hi ↦ hsame5 _ fun ⟨h1, h2⟩ ↦ cr4.blk_not_stk C ⟨_, List.mem_cons_self,
      inRange_off0 hi⟩ (by
        rw [C.stk_iff]
        dsimp only
        change (c.base + 8#64).toNat + 768 ≤ _ at h1
        change _ < (c.base + 8#64).toNat + 1280 at h2
        omega), fun j hj ↦ ?_⟩
  have := h5.pows j hj
  rwa [show powA L j = powW c j by
    show c.base + 8#64 + BitVec.ofNat 64 (768 + 8 * j) = _
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_off,
      show 8 + (768 + 8 * j) = 776 + 8 * j by omega]] at this

end

end ProverX64V3Clmul.Hints.NewProof
