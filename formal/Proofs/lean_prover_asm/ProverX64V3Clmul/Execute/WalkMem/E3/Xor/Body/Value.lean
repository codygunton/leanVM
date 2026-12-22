module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.ValueLanes
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the value

- `On.val_wf`, `On.val_match`: the value's environment (the lookup `.LCPI484_0`, region `5`).
- `cover_step`: `ac`'s cover test (`5545`) and `Mem::grow`, to the put (`5549`).
- `valueOk`: `ValueOk`: the value's walk (`vW`), its lanes `arithVal`'s (`valT_eval`), stored;
  then `cover_step`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem
open ProverX64V3Clmul.Execute.WalkMem.E3 (slot_load mem_load slot_above)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (rsp_call rsp_R reg_ma reg_kept atR atR_rsp
  grow_used)
open ProverAsm.FieldE (F192)
open ProverAsm.Model.Execute (Mem maxCells)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData}

/-! ## The value's environment -/

theorem lookup0_mem_roData : (addrOf lcpi0Label, 16) ∈ roData := by
  simp [roData]

/-- **The value's environment is well formed**: the lookup `.LCPI484_0` is read-only data. -/
theorem On.val_wf {s : LS} {m : MachineData} (h : On c s L m) (ret : BitVec 64) :
    (c.env m [(addrOf lcpi0Label, 16)] [5] ret).WFRo := by
  have hq := h.held.roOk _ lookup0_mem_roData
  refine h.env_wf (fun e he ↦ ?_) (fun e he r hr ↦ ?_) fun j j' e e' hne _ hj hj' ↦ ?_
  · rw [List.mem_singleton] at he; subst he; exact ⟨hq.1, hq.2.1⟩
  · rw [List.mem_singleton] at he; subst he
    exact (h.held.ro r (List.mem_append_left _ hr) _ lookup0_mem_roData).symm
  · rcases j with _ | j <;> rcases j' with _ | j' <;> simp at hj hj' hne

/-- **The value's state** (`sVal`): the lookup's words, it and the slots `96`, `48`, `1936`
16-aligned. -/
theorem On.val_match {s : LS} {m : MachineData} (h : On c s L m) (ret : BitVec 64) :
    Match (c.env m [(addrOf lcpi0Label, 16)] [5] ret) sVal m := by
  set env := c.env m [(addrOf lcpi0Label, 16)] [5] ret with henv
  have hb5 : env.regions[5]? = some (addrOf lcpi0Label, 16) := rfl
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hW := h.held.wconsts
  have hal := h.align
  obtain ⟨hS, hR⟩ := h.stackN
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  refine h.handler_match (fun l hl ↦ ?_) (fun q hq ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun w hw i hi ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
  · rw [List.mem_singleton] at hl; subst hl; exact Env.base_eq hb5
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
      rw [Env.base_eq hb5, show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add]
      simp only [BitVec.toNat_ofInt]
      have := hW.2.2.2.1
      norm_num
      omega
    all_goals
      simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
      rw [Env.base_eq hb0, show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, hR8]
      simp only [BitVec.toNat_ofInt]
      norm_num
      omega
  · simp only [gWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp only at hi ⊢ <;> rw [Env.base_eq hb5]
    · show m.dmem.get? (addrOf lcpi0Label + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 Field.Powers.gSpillLo) i)
      rw [hW.2.2.1 (0 + i) (by simp [lcpi0Bytes]; omega)]
      interval_cases i <;> rfl
    · show m.dmem.get? (addrOf lcpi0Label + BitVec.ofNat 64 (8 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 Field.Powers.gSpillHi) i)
      rw [hW.2.2.1 (8 + i) (by simp [lcpi0Bytes]; omega)]
      interval_cases i <;> rfl

/-- **The tag test** is `Xor`'s. -/
theorem tagC_eval {env : Env} {isXor : Bool} {m : MachineData} (hr : env.regs .r15 = reg m .r15)
    (ht : TagR15 isXor m) : tagC.eval env = isXor := by
  unfold TagR15 at ht
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.regs .r15) (env.regs .r15))
    (BitVec.ofNat 64 0) = isXor
  rw [hr]
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self]
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), ht]
  cases isXor <;> decide

/-! ## `ac`'s cover -/

/-- **`ac`'s cover test** (`5545`), `ac` at `128(%rsp)`: `Mem::grow(ma, ac)` when `used ≤ ac`
(`vG`, `vR`); at the put (`5549`) the loop with the `Mem` `ensure ac` (the runtime and the
headers perhaps changed), `ac` below its `used`, a step, RBX, R14, R15 and the frame above `R`
kept. -/
theorem cover_step (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {s : LS} {m : MachineData} (h : On c s L m) {a : Nat}
    (ha : a < 2 ^ 32) (h128 : WordAt m.dmem (c.slot 128) 8 a) {R : MachineState → Prop}
    (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st : MachineState, st.pc = Host.addrOf (k + 5549) →
      ∀ (σ' : RtState) (hm' : MemHdrs) (tb' : Option Hints.GPowHdr),
      On c { s with σ := σ', mem := s.mem.ensure a, hm := hm', tb := tb' } L st.data →
      Step c s { s with σ := σ', mem := s.mem.ensure a, hm := hm', tb := tb' } [] m st.data →
      a < (s.mem.ensure a).used → (∀ x ∈ [Reg64.rbx, .r14, .r15], reg st.data x = reg m x) →
      (∀ p, InRange c.R walkFrame p → st.data.dmem.get? p = m.dmem.get? p) →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + 5545)⟩ := by
  have H := h.held
  have hwf : (c.env m [] [] 0).WFRo := h.env_wf (by simp) (by simp) (by simp)
  have hm0 : Match (c.env m [] [] 0) sNone m :=
    h.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hused : (c.env m [] [] 0).load 2 736 8 = BitVec.ofNat 64 s.mem.used :=
    mem_load (o := 736) H.mem.mem.used
  have hu64 : s.mem.used < 2 ^ 64 := by have := E1.wordAt_lt H.mem.mem.used; simpa using this
  have haS : (Sym.load 0 136 8).eval (c.env m [] [] 0) = BitVec.ofNat 64 a :=
    slot_load (o := 128) h128
  have hle := E3.Set.grow_eval (t := .load 0 136 8) hused haS hu64 (by omega)
  obtain ⟨hwT, hmemT, hrspT, hkT⟩ := vT_leaves
  obtain ⟨⟨hwG, hfG, hrspG, hrdiG, hrsiG, hkG⟩, ⟨hmemR, hrspR, hkR⟩⟩ := vG_leaves
  have hcs : ∀ x ∈ [Reg64.rbx, .r14, .r15], calleeSaved x = true := by decide
  refine walk_then hpl hwT hwf ⟨trivial, trivial, trivial⟩ rfl hm0
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- `used ≤ ac`: `Mem::grow(ac)`, then on to the put.
    have hge : s.mem.used ≤ a := by
      have := hle.symm.trans hc.1; simpa using this
    have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq_ro hwf hmemT
    have hon1 : On c s L st1.data := h.congr hd1 ((rsp_R hm1 hrspT).trans h.rsp.symm) hm1.df
    have hk1 : ∀ x ∈ [Reg64.rbx, .r14, .r15], reg st1.data x = reg m x := fun x hx ↦
      reg_kept hm1 (hkT x hx)
    have h128' : WordAt st1.data.dmem (c.slot 128) 8 a := by rw [hd1]; exact h128
    have hwfG : (c.env st1.data [] [] (Host.addrOf (k + 6688)).toBitVec).WFRo :=
      hon1.env_wf (by simp) (by simp) (by simp)
    have hmG : Match (c.env st1.data [] [] (Host.addrOf (k + 6688)).toBitVec) sNone st1.data :=
      hon1.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    refine walk_then hpl vG hwfG ⟨rfl, trivial⟩ hpc1 hmG ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
    obtain ⟨honv, hstv, hfrv⟩ := hon1.retLeaf hwfG hm2 hwG hfG (m' := atR c st2.data) rfl rfl
      (atR_rsp _)
    have hk2 : ∀ x ∈ [Reg64.rbx, .r14, .r15], reg st2.data x = reg m x := fun x hx ↦
      (reg_kept hm2 (hkG x hx)).trans (hk1 x hx)
    have hrsi : reg st2.data .rsi = BitVec.ofNat 64 a := by
      show st2.data.regs.get64 .rsi = _
      rw [hm2.regs .rsi _ hrsiG]
      exact slot_load (o := 128) h128'
    refine honv.growCall hg hbaby hpc2 rfl (hm2.df.trans hon1.df) (rsp_call hm2 hrspG)
      (reg_ma hm2 hrdiG) hrsi ha hge hstop
      fun st3 hpc3 σ' hm' tb' hon3 hst3 hcs3 hfr3 ↦ ?_
    have hwf3 : (c.env st3.data [] [] 0).WFRo := hon3.env_wf (by simp) (by simp) (by simp)
    have hm3 : Match (c.env st3.data [] [] 0) sNone st3.data :=
      hon3.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    refine walk_then hpl vR hwf3 ⟨trivial, trivial⟩ hpc3 hm3 ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
    have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq_ro hwf3 hmemR
    have hon4 := hon3.congr hd4 ((rsp_R hm4 hrspR).trans hon3.rsp.symm) hm4.df
    have hst4 : Step c s { s with σ := σ', mem := s.mem.grow a, hm := hm', tb := tb' } [] m
        st4.data :=
      Step.trans h hon1 (Step.of_fixed h (fun p hp ↦ by rw [hd1]; exact hp) (W := fun _ ↦ False)
        (fun p _ ↦ by rw [hd1]) (fun _ hp ↦ hp.elim))
        (Step.trans hon1 honv hstv (Step.trans honv hon3 hst3 (Step.of_fixed hon3
          (fun p hp ↦ by rw [hd4]; exact hp) (W := fun _ ↦ False) (fun p _ ↦ by rw [hd4])
          (fun _ hp ↦ hp.elim))))
    rw [← ensure_of_ge hge] at hon4 hst4
    refine cont st4 hpc4 σ' hm' tb' hon4 hst4 (by rw [ensure_of_ge hge, grow_used]; omega)
      (fun x hx ↦ (reg_kept hm4 (hkR x hx)).trans ((hcs3 x (hcs x hx)).trans (hk2 x hx)))
      fun p hp ↦ ?_
    rw [hd4, hfr3 p hp]
    exact (hfrv p hp).trans (by rw [hd1])
  · -- `ac < used`: on to the put.
    have hlt : a < s.mem.used := by
      have := hle.symm.trans hc.1; simpa using this
    have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq_ro hwf hmemT
    have hon1 : On c s L st1.data := h.congr hd1 ((rsp_R hm1 hrspT).trans h.rsp.symm) hm1.df
    have hx : { s with σ := s.σ, mem := s.mem.ensure a, hm := s.hm, tb := s.tb } = s := by
      rw [ensure_of_lt' hlt]
    refine cont st1 hpc1 s.σ s.hm s.tb (by rw [hx]; exact hon1) (by
      rw [hx]
      exact Step.of_fixed h (fun p hp ↦ by rw [hd1]; exact hp) (W := fun _ ↦ False)
        (fun p _ ↦ by rw [hd1]) (fun _ hp ↦ hp.elim)) (by rw [ensure_of_lt' hlt]; exact hlt)
      (fun x hx ↦ reg_kept hm1 (hkT x hx)) fun p _ ↦ by rw [hd1]

/-! ## The value -/

/-- **The value**: `ValueOk`, from `Mem::grow`'s specification. -/
theorem valueOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (hg : MemGrowSpec rt S)
    (hbaby : BabyBlocksPos) : ValueOk K rt S := by
  intro k hpl c s0 L isXor a b cc m0 x1 s m hK hrt hS h0 hV
  subst hrt hS
  set va := (readA x1 (s0.r.fp + a)).1 with hva
  set vb := (readB x1 (s0.r.fp + a) (s0.r.fp + b)).1 with hvb
  have hon := hV.run.on
  have hnw := hon.frame_noWrap
  have hmc : maxCells = 2 ^ 28 := rfl
  have hc32 : s0.r.fp + cc < 2 ^ 32 := by have := hV.op.ltC; omega
  set env := c.env m [(addrOf lcpi0Label, 16)] [5] 0 with henv
  have hwf : env.WFRo := On.val_wf hon 0
  have hm : Match env sVal m := On.val_match hon 0
  have hA : opF opA env = laneF va := by
    show (⟨(Sym.load 0 104 8).eval env, (Sym.load 0 112 8).eval env, (Sym.reg .rbp).eval env⟩
      : F192) = ⟨_, _, _⟩
    rw [show (Sym.load 0 104 8).eval env = _ from slot_load (o := 96) hV.a0,
      show (Sym.load 0 112 8).eval env = _ from slot_load (o := 104) hV.a1,
      show (Sym.reg .rbp).eval env = _ from hV.a2, ofNat_lane, ofNat_lane, ofNat_lane]
  have hB : opF opB env = laneF vb := by
    show (⟨(Sym.load 0 56 8).eval env, (Sym.load 0 64 8).eval env, (Sym.reg .rbx).eval env⟩
      : F192) = ⟨_, _, _⟩
    rw [show (Sym.load 0 56 8).eval env = _ from slot_load (o := 48) hV.b0,
      show (Sym.load 0 64 8).eval env = _ from slot_load (o := 56) hV.b1,
      show (Sym.reg .rbx).eval env = _ from hV.b2, ofNat_lane, ofNat_lane, ofNat_lane]
  have hval := valT_eval hA hB isXor
  set v := valOf isXor x1 (s0.r.fp + a) (s0.r.fp + b) with hv
  have hl0 : ((valT isXor 0).eval env).toNat = v.c0.lane.toNat := by
    rw [show (valT isXor 0).eval env = (opF (valT isXor) env).c0 from rfl, hval]; rfl
  have hl1 : ((valT isXor 1).eval env).toNat = v.c1.lane.toNat := by
    rw [show (valT isXor 1).eval env = (opF (valT isXor) env).c1 from rfl, hval]; rfl
  have hl2 : (valT isXor 2).eval env = BitVec.ofNat 64 v.c2.lane.toNat := by
    rw [show (valT isXor 2).eval env = (opF (valT isXor) env).c2 from rfl, hval, ofNat_lane]; rfl
  have hstop : ∀ st', AtStop st' → Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Host.addrOf (k + 5549) ∧ ∃ s', AtPut c s0 L m0 isXor a b cc x1 s' st'.data) ∨
      AtStop st') st' := fun st' h ↦ .done _ (.inr h)
  -- A leaf of the value, its lanes `valT isXor`.
  have after : ∀ (S : SState) (st1 : MachineState), ValLeaf (valT isXor) S →
      Match env S st1.data → st1.pc = Host.addrOf (k + 5545) →
      Eventually (step1 Host.exe) (fun st' ↦
        (st'.pc = Host.addrOf (k + 5549) ∧ ∃ s', AtPut c s0 L m0 isXor a b cc x1 s' st'.data) ∨
        AtStop st') st1 := by
    intro S st1 hL hm1 hpc1
    obtain ⟨hw, hok, h104, h112, h1944, h1952, h1960, hrbx, hrsp, hk⟩ := hL
    obtain ⟨hon1, hkeep1, hstep1⟩ := hon.leaf hwf hm1 hrsp hw hok
    have kept : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
        limV.all (fun q ↦ if q.1 = 0 then decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)
          else decide (q.2.2 ≤ ((fixedSizes ++ [16])[q.1]?).getD 0))
          = true →
        WordAt m.dmem (c.slot o) n v → WordAt st1.data.dmem (c.slot o) n v :=
      fun hle hn hmiss hw' ↦ hon.slot_kept hwf hm1 hw (by decide) hle hn hmiss hw'
    have hrun1 : XRun c s0 L m0 s st1.data :=
      hV.run.next' h0 hon1 hstep1 hkeep1 (kept (by decide) (by decide) (by decide) hV.run.count)
    have hk1 : ∀ r ∈ [Reg64.r14, .r15], reg st1.data r = reg m r := fun r hr ↦
      reg_kept hm1 (hk r hr)
    have hrbx1 : reg st1.data .rbx = BitVec.ofNat 64 v.c2.lane.toNat :=
      (hm1.regs .rbx _ hrbx).trans hl2
    have sp0 : ∀ {o : Nat}, o + 8 + 8 ≤ frameBytes →
        (∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (valT isXor 0, i)) →
        WordAt st1.data.dmem (c.slot o) 8 v.c0.lane.toNat := fun hle hw' ↦ by
      have := E3.Set.spill_word hm1 hle hw'; rwa [hl0] at this
    have sp1 : ∀ {o : Nat}, o + 8 + 8 ≤ frameBytes →
        (∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (valT isXor 1, i)) →
        WordAt st1.data.dmem (c.slot o) 8 v.c1.lane.toNat := fun hle hw' ↦ by
      have := E3.Set.spill_word hm1 hle hw'; rwa [hl1] at this
    have sp2 : WordAt st1.data.dmem (c.slot 1952) 8 v.c2.lane.toNat := by
      have := E3.Set.spill_word hm1 (o := 1952) (by decide) h1960
      rwa [hl2, E1.toNat_ofNat_lt (by have := v.c2.lane.toNat_lt; omega)] at this
    obtain ⟨d1, pc1⟩ := st1
    dsimp only at hpc1
    subst hpc1
    refine cover_step hpl hg hbaby hon1 hc32 (kept (by decide) (by decide) (by decide) hV.c128)
      hstop fun st2 hpc2 σ' hm' tb' hon2 hstep2 hlt hregs hfr ↦ .done _ (.inl ⟨hpc2,
        { s with σ := σ', mem := s.mem.ensure (s0.r.fp + cc), hm := hm', tb := tb' }, ?_⟩)
    have carry : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → WordAt d1.dmem (c.slot o) n v →
        WordAt st2.data.dmem (c.slot o) n v := fun hle hn hw' ↦
      wordAt_keep hw' fun p hp ↦ hfr p (slot_above hnw hle hn hp)
    exact
      { run := hrun1.next h0 hon2 hstep2 hfr
        op := hV.op
        same := hV.same
        solved := hV.solved
        mem := by show s.mem.ensure _ = _; rw [hV.mem]
        used := hlt
        w0 := carry (by decide) (by decide) (sp0 (o := 1936) (by decide) h1944)
        w1 := carry (by decide) (by decide) (sp1 (o := 1944) (by decide) h1952)
        w2 := carry (by decide) (by decide) sp2
        e0 := carry (by decide) (by decide) (sp0 (o := 96) (by decide) h104)
        e8 := carry (by decide) (by decide) (sp1 (o := 104) (by decide) h112)
        e16 := (hregs .rbx (by simp)).trans hrbx1
        cntA := carry (by decide) (by decide) (kept (by decide) (by decide) (by decide) hV.cntA)
        cntB := (hregs .r14 (by simp)).trans ((hk1 .r14 (by simp)).trans hV.cntB)
        tag := by
          unfold TagR15
          rw [hregs .r15 (by simp), hk1 .r15 (by simp)]
          exact hV.tag
        c128 := carry (by decide) (by decide) (kept (by decide) (by decide) (by decide) hV.c128)
        c112 := carry (by decide) (by decide) (kept (by decide) (by decide) (by decide) hV.c112) }
  refine walk_then hpl vW_leaves hwf ⟨trivial, trivial, trivial⟩ rfl hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · have ht : isXor = true := (tagC_eval (env := env) rfl hV.tag).symm.trans hc.1
    subst ht
    exact after _ st1 xorVal_leaf hm1 hpc1
  · have ht : isXor = false := (tagC_eval (env := env) rfl hV.tag).symm.trans hc.1
    subst ht
    exact after _ st1 mulVal_leaf hm1 hpc1

end

#guard_axioms valueOk

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
