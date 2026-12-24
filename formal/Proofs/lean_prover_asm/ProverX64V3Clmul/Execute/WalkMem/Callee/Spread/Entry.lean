module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.HeadStep

/-!
# `Mem::spread` (x86-64): the entry

`entry_step`: from `Mem::spread`'s first directive, the six pushes and `malloc(4)` (`wEnt`); null
ends at `handle_alloc_error` (`wNull`, `wAlloc`), a stop; else the stack `[c]` in the new block,
`out` and `v`'s lanes in the frame, RBP `1` (`wAlloc`): the pop with the stack `[c]`.

- `word_written4`: a `u32` a leaf writes whole;
- `SCtx.Pre.v_ext`, `SInv.v_word`: no byte of `v` is one a run hands out, so `v` keeps its word;
- `SCtx.Pre.sub_frame`: a callee's stack at the frame's base;
- `entry_saved`: the pushes and the return address at the entry's leaf.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute.MemSpread
open ProverX64V3Clmul.KeccakGkr (Frame not_inRange_of_apart' toNat_add_of_lt)
open ProverX64V3Clmul.Execute.SegWalk (inRange_of_lt errBytes u32Arg WordE)
open ProverAsm.Statement.RawVec (RawVecAt)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (K)

public section

section
variable [Kraken.Labels] {env : Env} {S : SState} {st : MachineData}

/-- **A `u32` a leaf writes whole.** -/
theorem word_written4 (hm : Match env S st) {r : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) {o : Nat} (hle : o + 4 ≤ sz) {v : Sym}
    (hw : ∀ i < 4, findWrite r (o + i) S.mem = some (v, i)) (hv : (v.eval env).toNat < 2 ^ 32) :
    WordAt st.dmem (b + BitVec.ofNat 64 o) 4 (v.eval env).toNat :=
  wordAt_of_digits (by simpa using hv) fun i hi ↦ by
    have := hm.bytesAt_write hb hle hw i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this]
    unfold Sym.byteOf
    rw [Nat.pow_mul]

omit [Kraken.Labels] in
theorem trunc32_toNat (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat = x.toNat % 2 ^ 32 := by
  simp [UnOp.apply, ext, low, Width.bits]
  exact lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)

end

section
variable [Kraken.Labels] {c : SCtx} {s : St} {tmp : List Region} {m : MachineData}

/-- No byte of `v` is one a run hands out. -/
theorem SCtx.Pre.v_ext (hP : c.Pre) : ∀ i < 24, ¬ c.Src (c.vp + BitVec.ofNat 64 i) := by
  obtain ⟨hom, honw, hoown, -, -⟩ := hP.2.2.1
  exact hP.notSrc honw hom
    (fun i hi ho ↦ hoown _ ⟨_, List.mem_singleton_self _, inRange_of_lt _ hi⟩ ho)
    (fun r hr ↦ (hP.2.2.2.1 r (List.mem_cons_of_mem _ hr)).2)

/-- **`v`'s word** through the run. -/
theorem SInv.v_word (h : SInv c s tmp m) (hP : c.Pre) : WordE m.dmem c.vp c.v := by
  obtain ⟨hom, honw, hoown, -, hoap⟩ := hP.2.2.1
  have hT : OffTable s.tb [(c.vp, 24)] := h.tableOff (by decide) honw hP.v_ext hP.2.2.2.2.2.1
  have houtnw : NoWrap c.out errBytes := hP.2.1.2.1
  have hag : ∀ i < 24, m.dmem.get? (c.vp + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (c.vp + BitVec.ofNat 64 i) := fun i hi ↦
    h.agreeRo hP honw (fun j hj ho ↦ hoown _ ⟨_, List.mem_singleton_self _, inRange_of_lt _ hj⟩ ho)
      hom (fun r hr ↦ (hP.2.2.2.1 r hr).2) hoap hT
      (fun j hj hin ↦ not_inRange_of_apart' houtnw honw hP.2.2.2.2.2.2.2.1 hin
        (inRange_of_lt _ hj)) hi
  obtain ⟨w0, w8, w16⟩ := hP.2.2.2.2.2.2.2.2.2.2.1
  have tr : ∀ o, o + 8 ≤ 24 → ∀ v, WordAt c.m0.dmem (c.vp + BitVec.ofNat 64 o) 8 v →
      WordAt m.dmem (c.vp + BitVec.ofNat 64 o) 8 v := fun o ho v hv ↦
    WordAt.of_agree hv fun i hi ↦ by rw [addr_add]; exact hag _ (by omega)
  have e0 : c.vp + BitVec.ofNat 64 0 = c.vp := BitVec.add_zero _
  refine ⟨?_, tr 8 (by decide) _ w8, tr 16 (by decide) _ w16⟩
  have := tr 0 (by decide) _ (by rw [e0]; exact w0)
  rwa [e0] at this

/-- **A callee's stack at the frame's base** is inside the call's. -/
theorem SCtx.Pre.sub_frame (hP : c.Pre) (hr : rspOf m = c.F) :
    (∀ p, scratchRet m c.S p → scratchRet c.m0 c.T p) ∧
      ∀ p, scratch m c.S p → scratch c.m0 c.T p := by
  have hF := hP.F_toNat
  have hT := hP.1.rt.1.1
  have e : c.T = c.S + 352 := rfl
  exact hP.within (by rw [hr]; omega) (by rw [hr]; omega)

/-- The runtime's precondition at a call at the frame's base. -/
theorem SInv.rtPre_frame (h : SInv c s tmp m) (hP : c.Pre) (hr : rspOf m = c.F) :
    RtPre c.rt c.S s.σ m := by
  have hF := hP.F_toNat
  have hT := hP.1.rt.1.1
  have e : c.T = c.S + 352 := rfl
  exact h.rtPre hP (by rw [hr]; omega) (by rw [hr]; omega) (hP.sub_frame hr).1

/-- **A call at the frame's base**: the callee's stack inside the call's, its writes on it, so the
frame is kept. -/
theorem SInv.call_frame (h : SInv c s tmp m) (hP : c.Pre) (hr : rspOf m = c.F) {m' : MachineData}
    {σ' : RtState} {G : BitVec 64 → Prop} (hF : Frame c.rt s.σ σ' (scratch m c.S) G m m')
    (hG : ∀ q, G q → ¬ scratchRet c.m0 c.T q) : FrameAgree c 0 m.dmem m'.dmem := by
  have hF0 := hP.F_toNat
  have hT := hP.1.rt.1.1
  have e : c.T = c.S + 352 := rfl
  exact h.call_frameAgree hP hF hG (by rw [hr]; omega) (by rw [hr]; exact (BitVec.add_zero _).symm)
    (by decide)

omit [Kraken.Labels] in
theorem pushSlots_get (j : Nat) (hj : j < 6) :
    pushSlots[j]'(by simp [pushSlots]; omega) = (pushed[j]'(by simp [pushed]; omega), 304 + 8 * j) := by
    interval_cases j <;> rfl

/-- **The pushes and the return address** at a leaf of a walk from the entry whose writes are the
pushes and below the frame's `352`. -/
theorem entry_saved {env : Env} {S : SState} {st : MachineData}
    (hm : Match env S st) (h0 : env.regions[0]? = some (c.F, frameBytes))
    (hregs : ∀ r, env.regs r = reg c.m0 r) (hmem0 : env.mem0 = c.m0.dmem)
    (hb : frameBelow S.mem 352 = true) (hp : pushesOk S.mem = true) : Saved0 c st.dmem := by
  have hall : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 352 := fun w hw ↦ by
    have := List.all_eq_true.mp hb w hw
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact this
  refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · have hpj := List.all_eq_true.mp hp _ (List.getElem_mem (l := pushSlots) (by simp [pushSlots]; omega))
    rw [pushSlots_get j hj] at hpj
    have hw := word_written hm h0 (o := 304 + 8 * j) (by unfold frameBytes; omega)
      (v := .reg (pushed[j]'(by simp [pushed]; omega))) fun i hi ↦ by
        have := List.all_eq_true.mp hpj i (List.mem_range.mpr hi)
        simpa using this
    rwa [show (Sym.reg _).eval env = _ from hregs _] at hw
  · rw [hm.mem 0 c.F frameBytes h0 (352 + i) (by unfold frameBytes; omega), memByte,
      findWrite_none fun w hw' _ ↦ .inl (by have := hall w hw'; omega), hmem0, c.F_add]

end

variable [Host] {c : SCtx} {k : Nat}

/-- **The entry**: from `Mem::spread`'s first directive, the pop with the stack `[c]`. -/
theorem entry_step (hP : c.Pre) (hp : Placed code k) (hmal : MallocSpec c.rt c.S) : Entry c k := by
  have hgot : "malloc" ∈ runtimeSyms := by decide
  have hB := hP.base
  obtain ⟨hgw, hgnw, -⟩ := (hP.1.rt.2.2.2.2.1).1 _ hgot
  let env : Env := { Env.ofMachine c.m0 [(c.F, frameBytes), (c.ma, 768), (c.vp, 24),
    (gotAddr "malloc", 8)] (fun _ ↦ 0) (Host.addrOf (k + 14)).toBitVec with roRegions := [1, 2, 3] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hB.frame, hB.frameNw⟩, ⟨hB.mem, hB.memNw⟩, ⟨hB.v, hB.vNw⟩,
      ⟨hgw.1, hgnw⟩, trivial⟩ fun r r' b b' n n' hr hne h1 h2 ↦ ?_
    rcases r with _ | _ | _ | _ | r
    · simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rcases r' with _ | _ | _ | _ | r'
      · exact absurd rfl hne
      · simp only [env, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact hB.fm
      · simp only [env, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact hB.fv
      · simp only [env, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact hP.apart_frame (by decide) fun i hi ↦ hP.1.rt.2.2.2.2.2 _ hgot i hi
      · simp [env, Env.ofMachine] at h2
    · exact absurd (by simp [env]) hr
    · exact absurd (by simp [env]) hr
    · exact absurd (by simp [env]) hr
    · simp [env, Env.ofMachine] at h1
  have hm0 : Match env entS c.m0 := by
    refine (((match_ofMachine_ro (m := c.m0) (regions := [(c.F, frameBytes), (c.ma, 768),
      (c.vp, 24), (gotAddr "malloc", 8)]) (ro := [1, 2, 3]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + 14)).toBitVec) (sregions := [frameBytes, 768, 24, 8])
      (known := [(.rsp, .ptr 0 352), (.rsi, .ptr 1 0), (.rcx, .ptr 2 0)])
      (labels := [(gotLabel "malloc", 3)]) (bounds := []) (aliases := []) ⟨rfl, rfl, rfl, rfl, trivial⟩
      ⟨?_, ?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial).withVReg .mm0 (vecOk_vreg .mm0)).withVReg
        .mm1 (vecOk_vreg .mm1) |>.withVReg .mm2 (vecOk_vreg .mm2)).withVReg .mm3 (vecOk_vreg .mm3)
    · show rspOf c.m0 = c.F + BitVec.ofInt 64 352
      unfold SCtx.F
      rw [show BitVec.ofInt 64 352 = 352#64 from rfl, BitVec.sub_add_cancel]
    · show c.ma = c.ma + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show c.vp = c.vp + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨hrsp0, hrbx0, hrbp0, hrdi0, hr120, hr150, hbelow, hpush⟩ := wEnt_S0
  refine walk_then hp wEnt_eq hwf ⟨rfl, trivial⟩ rfl hm0 ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hall : ∀ w ∈ wEnt.S0.mem, w.r = 0 ∧ w.off + w.n ≤ 352 := fun w hw ↦ by
    have := List.all_eq_true.mp hbelow w hw
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact this
  have I1 : SInv c ⟨c.σ0, c.hm0, c.x0, c.tb0⟩ [] st1.data := hP.sinv0.leaf hP hwf rfl rfl hm1
    (fun w hw ↦ .inl (hall w hw)) (hm1.df.trans hP.1.df)
  have hrsp1 : rspOf st1.data = c.F := by
    show st1.data.regs.get64 .rsp = _
    rw [leaf_ptr hm1 hrsp0]
    exact BitVec.add_zero _
  have hsv1 : Saved0 c st1.data.dmem := entry_saved hm1 rfl (fun _ ↦ rfl) rfl hbelow hpush
  have hsub := hP.sub_frame hrsp1
  have ht : Int64.ofBitVec ((Sym.load 3 0 8).eval env) = Kraken.label! "malloc" :=
    got_pc rfl hgw
  have hrdi : (reg st1.data .rdi).toNat = 4 := by
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hrdi0]; rfl
  refine callAt_leaf (env := env) hpc1 ht (hmal c.σ0)
    ⟨I1.rtPre_frame hP hrsp1, by rw [hrdi]; decide, I1.df⟩
    fun st2 hpc2 hrsp2 ⟨⟨σ', hpost, hres⟩, hdf2⟩ ↦ ?_
  rw [hrdi] at hres
  have hsv := hpost.1.1
  have hrsp2' : rspOf st2.data = c.F + 8#64 := by rw [hrsp2, hrsp1]
  have hr12 : reg st2.data .r12 = c.ma := (hsv .r12 rfl).trans ((leaf_ptr hm1 hr120).trans
    (by rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl))
  have hr15 : reg st2.data .r15 = c.vp := (hsv .r15 rfl).trans ((leaf_ptr hm1 hr150).trans
    (by rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl))
  have hstop : ∀ (env' : Env) (st' : MachineState) {i : Nat},
      Stop.Ok env' k st' (.call "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error" i) →
      AtStop st' := fun env' st' _ h ↦ ⟨_, by simp [stopEntries], h.1⟩
  rcases hres with ⟨hp0, hl⟩ | ⟨hp0, hh, -, hl⟩
  · -- `malloc` failed: `handle_alloc_error`.
    let env2 := senv c.F c.ma c.vp st2.data [] [] (fun _ ↦ 0) (Host.addrOf (k + 276)).toBitVec
    have hwf2 : env2.WFRo := senv_wf (hB.kept fun q hq ↦ hpost.1.2 _ (I1.step.frame.1 _ hq))
      (fun _ he ↦ absurd he List.not_mem_nil) fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
    have hm2 : Match env2 nullS st2.data := match_body trivial ⟨by
      show reg st2.data .rax = BitVec.ofNat 64 0; rw [hp0]; rfl, trivial⟩ hrsp2' hr12 hr15 trivial trivial
    refine walk_then hp wNull_eq hwf2 (by simp [AllOf, Stop.RetOk]; rfl) hpc2 hm2
      ⟨fun st3 ⟨_, _, hpc3⟩ ↦ .done _ (.inr (hstop _ _ hpc3)), trivial⟩
  -- The stack's block, `[c]`.
  have I2 := I1.alloc hP hsub.1 hsub.2 (KeccakGkr.RtPost.of_frame hpost.1.1 (Frame.of_post hpost)
    fun _ h ↦ h) hh hl (by decide) hdf2
  set p := reg st2.data .rax with hpdef
  let s2 : St := ⟨σ', c.hm0, c.x0, c.tb0⟩
  let th : VecHdr := ⟨1#64, p⟩
  have hblk : th.block 4 = [(p, 4)] := VecHdr.block_of_ne (show (1#64 : BitVec 64) ≠ 0 by decide)
  have I2' : SInv c s2 (th.block 4) st2.data := by rw [hblk]; exact I2
  have hbt : (p, 4) ∈ s2.hm.blocks s2.x ++ th.block 4 := by
    rw [hblk]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hoff := I2'.off_held hP hbt
  have hvap : Apart c.vp 24 p 4 := I2'.apart hP hbt (show 0 < 4 by decide) (by decide) hP.v_ext
  let env3 := senv c.F c.ma c.vp st2.data [(p, 4)] [] (fun _ ↦ 0) (Host.addrOf (k + 276)).toBitVec
  have hwf3 : env3.WFRo := senv_wf (I2'.base hP) (fun e he ↦ by
      rw [List.mem_singleton.mp he]; exact hoff) fun i hi _ ↦ by
    rcases i with _ | i
    · exact ⟨hvap, fun j hj hne ↦ absurd (by simp only [List.length_singleton] at hj; omega) hne⟩
    · simp at hi
  have hm3 : Match env3 allocS st2.data := match_body (sizes := [4]) ⟨rfl, trivial⟩
    ⟨(senv_ptr (senv_base (r := 0) rfl) rfl), trivial⟩ hrsp2' hr12 hr15 trivial trivial
  -- The frame and the saved registers after `malloc`.
  have hA2 : FrameAgree c 0 st1.data.dmem st2.data.dmem :=
    I1.call_frame hP hrsp1 (Frame.of_post hpost) fun _ h ↦ h.elim
  have hsv2 : Saved0 c st2.data.dmem := hsv1.agree hA2 (by decide)
  have hrbx : reg st2.data .rbx = c.out :=
    (hsv .rbx rfl).trans ((hm1.regs .rbx _ hrbx0).trans rfl)
  have hrbp : reg st2.data .rbp = UnOp.apply .trunc .W32 (reg c.m0 .rdx) :=
    (hsv .rbp rfl).trans ((hm1.regs .rbp _ hrbp0).trans rfl)
  have hv2 : WordE st2.data.dmem c.vp c.v := I2'.v_word hP
  obtain ⟨hb4, hrax4, hrbp4, hmem4⟩ := wAlloc_S1
  refine walk_then hp wAlloc_eq hwf3 (by simp [AllOf, Stop.RetOk]; rfl) hpc2 hm3
    ⟨fun st3 ⟨_, hc, _⟩ ↦ ?_, fun st3 ⟨hm4, _, hpc3⟩ ↦ ?_, trivial⟩
  · exfalso
    have hc := hc.1
    simp only [nullTest, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self, beq_iff_eq] at hc
    exact hp0 (by
      have : env3.base 3 + BitVec.ofInt 64 0 = p := by
        rw [senv_base (r := 0) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rw [← this]; exact hc)
  -- At the pop.
  have hw : ∀ w ∈ wAlloc.S1.mem, (w.r = 0 ∧ w.off + w.n ≤ 352) ∨ ∃ b n, env3.regions[w.r]? = some (b, n) ∧
      w.off + w.n ≤ n ∧ ∀ q, InRange b n q → InRegions (th.block 4) q ∨ InRange c.out errBytes q := by
    intro w hw
    rw [hmem4] at hw
    simp only [allocW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact .inl ⟨rfl, by decide⟩
      | exact .inr ⟨p, 4, rfl, le_rfl, fun q hq ↦ .inl ⟨(p, 4), by rw [hblk]; exact List.mem_singleton_self _, hq⟩⟩
  have I3 : SInv c s2 (th.block 4) st3.data := I2'.leaf hP hwf3 rfl rfl hm4 hw
    (hm4.df.trans hdf2)
  have hA3 : FrameAgree c 104 st2.data.dmem st3.data.dmem := leaf_frameAgree hm4 rfl fun w hw' _ ↦ by
    rw [hmem4] at hw'
    simp only [allocW, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have fw : ∀ o (v : Sym), (∀ i < 8, findWrite 0 (o + i) allocW = some (v, i)) → o + 8 ≤ frameBytes →
      WordAt st3.data.dmem (c.F + BitVec.ofNat 64 o) 8 (v.eval env3).toNat := fun o v hv ho ↦
    word_written hm4 rfl ho fun i hi ↦ by rw [hmem4]; exact hv i hi
  have hl2 : ∀ o, (Sym.load 2 o 8).eval env3 = env3.load 2 o 8 := fun _ ↦ rfl
  have hv0 : (Sym.load 2 0 8).eval env3 = BitVec.ofNat 64 c.v.c0.lane.toNat :=
    ProverAsm.Runtime.X64.Reserve.load_wordAt (by
      rw [senv_base2, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hv2.1)
  have hv8 : (Sym.load 2 8 8).eval env3 = BitVec.ofNat 64 c.v.c1.lane.toNat :=
    ProverAsm.Runtime.X64.Reserve.load_wordAt (by rw [senv_base2]; exact hv2.2.1)
  have hv16 : (Sym.load 2 16 8).eval env3 = BitVec.ofNat 64 c.v.c2.lane.toNat :=
    ProverAsm.Runtime.X64.Reserve.load_wordAt (by rw [senv_base2]; exact hv2.2.2)
  have lane : ∀ x : K, (BitVec.ofNat 64 x.lane.toNat).toNat = x.lane.toNat := fun x ↦ by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.lane.toNat_lt]
  have hcv : (u32Arg c.m0 .rdx) < 2 ^ 32 := BitVec.isLt _
  have hcell : WordAt st3.data.dmem (p + BitVec.ofNat 64 (4 * 0)) 4 (u32Arg c.m0 .rdx) := by
    have := word_written4 hm4 (r := 3) (o := 0) (b := p) (sz := 4) rfl le_rfl
      (v := .un .trunc .W32 (.reg .rbp)) (fun i hi ↦ by rw [hmem4]; interval_cases i <;> rfl)
      (by rw [show (Sym.un .trunc .W32 (.reg .rbp)).eval env3 = UnOp.apply .trunc .W32 (reg st2.data .rbp)
            from rfl, trunc32_toNat]; exact Nat.mod_lt _ (by decide))
    rw [show (Sym.un .trunc .W32 (.reg .rbp)).eval env3 = UnOp.apply .trunc .W32 (reg st2.data .rbp)
      from rfl, trunc32_toNat, hrbp, trunc32_toNat, Nat.mod_mod] at this
    exact this
  refine .done _ (.inl ⟨hpc3, s2, th, rfl, ⟨I3, body_leaf hm4 hb4, (hm4.regs .rbp _ hrbp4).trans rfl,
    (hm4.regs .rax _ hrax4).trans (by
      show env3.base 3 + BitVec.ofInt 64 0 = p
      rw [senv_base (r := 0) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]),
    ?_, ?_, ?_, hsv2.agree hA3 (by decide), fun q hq ↦ ?_⟩⟩)
  · have := fw 56 (.reg .rbx) (fun i hi ↦ by interval_cases i <;> rfl) (by decide)
    rwa [show (Sym.reg .rbx).eval env3 = reg st2.data .rbx from rfl, hrbx] at this
  · refine ⟨?_, ?_, ?_⟩
    · have := fw 96 (.load 2 0 8) (fun i hi ↦ by interval_cases i <;> rfl) (by decide)
      rwa [hv0, lane] at this
    · have := fw 88 (.load 2 8 8) (fun i hi ↦ by interval_cases i <;> rfl) (by decide)
      rwa [hv8, lane] at this
    · have := fw 80 (.load 2 16 8) (fun i hi ↦ by interval_cases i <;> rfl) (by decide)
      rwa [hv16, lane] at this
  · refine ⟨⟨?_, ?_⟩, le_rfl, show 4 * (1#64 : BitVec 64).toNat < 2 ^ 63 by decide, fun i hi ↦ ?_⟩
    · have := fw 32 (.lit 1) (fun i hi ↦ by interval_cases i <;> rfl) (by decide)
      exact this
    · have := fw 40 (.ptr 3 0) (fun i hi ↦ by interval_cases i <;> rfl) (by decide)
      have e : (Sym.ptr 3 0).eval env3 = p := by
        show env3.base 3 + BitVec.ofInt 64 0 = p
        rw [senv_base (r := 0) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rw [e] at this
      rwa [show c.F + 32#64 + 8#64 = c.F + BitVec.ofNat 64 40 by rw [BitVec.add_assoc]; rfl]
    · have hi0 : i = 0 := by simpa using hi
      subst hi0
      exact hcell
  · rw [List.mem_singleton.mp hq]; exact hcv

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
