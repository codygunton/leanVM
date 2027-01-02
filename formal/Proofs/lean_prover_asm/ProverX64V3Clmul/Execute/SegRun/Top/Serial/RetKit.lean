module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Exit
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Prep
public import ProverAsm.Model.Segments.WalkRowsEmits

/-!
# `segments::run`'s serial part (x86-64): the return of `walk::<Mem>`, what every return shares

The code after a call reads the result's first word (`-1` is `Ok`) and the low byte of its second
(the `bool`). `ret_words`: these words in the template's ghosts. `quiet_leaf`: a leaf that writes
nothing. `ret_tag`, `ret_flag`: the tests against the model's walk. `ret_err`: an error to `Ret`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (WalkState walkEmits)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Walk Interp execInterp)
open ProverX64V3Clmul.Hints (GPowHdr wordAt_of_kword)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegmentsRun (code)

public section

/-! ## The conditions of the leaves -/

section
variable [Host] {E : Env}

/-- The result's first word is not `Ok`'s. -/
theorem tag_ne {j : Nat}
    (h : (SBool.not (.cmp .eq .W64 (.var j) (.lit 18446744073709551615))).eval E = true) :
    E.vars j ≠ BitVec.ofNat 64 18446744073709551615 := by
  simpa only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne,
    ne_eq] using h

/-- The result's first word is `Ok`'s. -/
theorem tag_eq {j : Nat}
    (h : (SBool.not (.cmp .eq .W64 (.var j) (.lit 18446744073709551615))).eval E = false) :
    E.vars j = BitVec.ofNat 64 18446744073709551615 := by
  simpa only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] using h

/-- The test of the result's `bool`, a byte `v` of `0` or `1`. -/
theorem flag_iff {j v : Nat} (hv : (E.vars j).toNat % 256 = v) {b : Bool}
    (h : (SBool.not (.cmp .eq .W8 (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var j)))
      (.lit 1))).eval E = b) : v = 1 ↔ b = false := by
  subst h hv
  simp only [SBool.eval, CmpOp.apply, Sym.eval, UnOp.apply, Sym.bytesOf, low, Bool.not_eq_false',
    beq_iff_eq]
  rw [← BitVec.toNat_inj]
  simp only [toNat_ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

/-- The low half of a word. -/
theorem lo32_eval {j x : Nat} (h : (E.vars j).toNat % 2 ^ 32 = x) :
    (Sym.un (.bytes 0 4) .W64 (.var j)).eval E = BitVec.ofNat 64 x := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, UnOp.apply, Sym.bytesOf, BitVec.toNat_ofNat]
  omega

/-- The marks' bound fails. -/
theorem bound_fail {x : Nat} (hx : x < 2 ^ 32)
    (he : (Sym.un (.bytes 0 4) .W64 (.var 47)).eval E = BitVec.ofNat 64 x)
    (h : (SBool.or (.cmp .ult .W64 (.var 41) (.un (.bytes 0 4) .W64 (.var 47)))
      (.cmp .eq .W64 (.var 41) (.un (.bytes 0 4) .W64 (.var 47)))).eval E = true) :
    (E.vars 41).toNat ≤ x := by
  simp only [SBool.eval, he] at h
  simp only [Sym.eval, CmpOp.apply, low_W64, Bool.or_eq_true, BitVec.ult, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with h | h
  · simp only [BitVec.toNat_ofNat, Width.bits] at h
    omega
  · rw [h, BitVec.toNat_ofNat]
    omega

end

/-- **A walk that stops has not ended there.** -/
theorem stopped_head {S E : Type} {I : Interp S E} {stop : ProverAsm.Model.Segments.Stop} {s t : S}
    (h : Walk I stop s (.ok (true, t))) : I.head t = .ok false := by
  generalize hr : (Except.ok (true, t) : Except E (Bool × S)) = r at h
  induction h with
  | halt => cases hr
  | fault => cases hr
  | stopped hh _ => cases hr; exact hh
  | fail => cases hr
  | next _ _ _ _ ih => exact ih hr

/-- A walk that stops does so at an op of the program. -/
theorem stopped_pc {plan : ProverAsm.Model.Execute.Plan} (hpos : 0 < plan.prog.size)
    {stop : ProverAsm.Model.Segments.Stop} {s t : WalkState GPow}
    (h : Walk (execInterp plan) stop s (.ok (true, t))) : t.2.1.pc < plan.prog.size := by
  have hh : ProverAsm.Model.Execute.walkHead plan t.2.1 = .ok false := stopped_head h
  unfold ProverAsm.Model.Execute.walkHead at hh
  dsimp only at hh
  split_ifs at hh <;> omega

variable [Host] {c : Ctx} {it : BitVec 64} {g : Nat → BitVec 64} {σ : RtState}
  {bl lv : List Region} {tb : Option GPowHdr} {st : MachineState} {s y : WalkState GPow}
  {es es' : List ProverAsm.Model.Trace.Emit}

/-- **The marks' count**, the plan's word at `16`, is the program's length. -/
theorem plan16_eq {d : DataMem} (hso : Sofar c σ lv tb d)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads y es bl tb (c.virt d)) :
    wordOf c.m0.dmem (c.pl + 16#64) 8 = c.plan.prog.size ∧ 0 < c.plan.prog.size ∧
      c.plan.prog.size < 2 ^ 32 := by
  obtain ⟨ph, hs, -⟩ := h.shared
  have hP := c.K.shared_plan _ _ _ _ _ hs
  refine ⟨(WordAt.of_agree hP.atLen fun i hi ↦ ?_).2, hP.nonempty, hP.fits⟩
  have hr := (c.K.shared_hdr _ _ _ _ _ hs).2 (8 + i) (by omega)
  have e : c.pl + 8#64 + BitVec.ofNat 64 (8 + i) = c.pl + 16#64 + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc c.pl]
    rfl
  exact ((hso.image _ (.inr (.inl (e ▸ hr)))).2.2).symm

/-- The result's words in the ghosts of the template at a return: its first word, its second, and
the second's low byte. -/
theorem ret_words {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {a b : Nat}
    (hA : At2 c.k c.m0 frameSize (Out c) NoH B P g st c.rel)
    (h0 : (B.envAt c.k g st.data).base 0 = c.R - 8#64)
    (ha : (⟨0, 1032, 8, .var a⟩ : Write) ∈ B.words)
    (hb : (⟨0, 1040, 8, .var b⟩ : Write) ∈ B.words) :
    WordAt st.data.dmem (c.R + BitVec.ofNat 64 1024) 8 (g a).toNat ∧
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 1032) 8 (g b).toNat ∧
      (g b).toNat % 256 = wordOf st.data.dmem (c.R + 1024#64 + 8#64) 1 := by
  have hwb : WordAt st.data.dmem (c.R + BitVec.ofNat 64 1032) 8 (g b).toNat :=
    wordAt_frame (x := g b) (o := 1032) h0 fun j hj ↦ sc_known hA hb hj
  refine ⟨wordAt_frame (x := g a) (o := 1024) h0 fun j hj ↦ sc_known hA ha hj, hwb, ?_⟩
  have h1 : wordOf st.data.dmem (c.R + BitVec.ofNat 64 1032) (1 + 7) =
      wordOf st.data.dmem (c.R + BitVec.ofNat 64 1032) 1 +
        256 ^ 1 * wordOf st.data.dmem (c.R + BitVec.ofNat 64 1032 + BitVec.ofNat 64 1) 7 := by
    unfold wordOf
    rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
    congr 2
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp, BitVec.ofNat_add, BitVec.add_assoc, pow_add]
    ring
  have h2 : wordOf st.data.dmem (c.R + BitVec.ofNat 64 1032) (1 + 7) = (g b).toNat := hwb.2
  have h3 := ProverX64V3Clmul.Trace.wordOf_lt' st.data.dmem (c.R + BitVec.ofNat 64 1032) 1
  rw [show c.R + 1024#64 + 8#64 = c.R + BitVec.ofNat 64 1032 from
    (BitVec.add_assoc _ _ _).trans rfl,
    ← h2, h1]
  omega

/-- **A leaf that writes nothing**, with RSP `R`: the same memory, `Base` where it goes. -/
theorem quiet_leaf {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {i j : Nat}
    (hA : At2 c.k c.m0 frameSize (Out c) NoH B P g st c.rel)
    (h0 : (B.envAt c.k g st.data).base 0 = c.R - 8#64) (hb : Base c i σ lv tb st) {S : SState}
    {st1 : MachineState} (hm : Match (B.envAt c.k g st.data) S st1.data) (hmem : S.mem = [])
    (hsp : S.reg .rsp = some (.ptr 0 8)) (hpc : st1.pc = Host.addrOf (c.k + j)) :
    st1.data.dmem = st.data.dmem ∧ Base c j σ lv tb st1 := by
  have hd : st1.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
  have hr : rspOf st1.data = c.R := by
    refine (hm.regs .rsp _ hsp).trans ?_
    show (B.envAt c.k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
    rw [h0, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  exact ⟨hd, ⟨hpc, hr⟩, hm.df.trans hb.df, hd ▸ hb.saved, hd ▸ hb.sofar⟩

section
variable {x : WalkState GPow} {stop : ProverAsm.Model.Execute.Stop} {σ' : RtState}
  {own nb : List Region} {tb' : Option GPowHdr} {m1 m : MachineData} {a b : BitVec 64}

/-- **The result's first word is `Ok`'s** where the model's walk returns. -/
theorem ret_tag [LanesPin] (hW : Walked c x es stop σ σ' bl own nb tb tb' m1 m)
    (ha : WordAt m.dmem (c.R + BitVec.ofNat 64 1024) 8 a.toNat) :
    match ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 with
    | .ok _ => a = BitVec.ofNat 64 18446744073709551615
    | .error _ => a ≠ BitVec.ofNat 64 18446744073709551615 := by
  have hres := hW.res
  cases hw : ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 with
  | ok r =>
    obtain ⟨b, y⟩ := r
    rw [hw] at hres
    exact BitVec.eq_of_toNat_eq ((ha.2.symm.trans hres.1.2).trans rfl)
  | error e =>
    rw [hw] at hres
    obtain ⟨bl', eb, -, ⟨cap, _, _, _, _, hcap, hlt, _⟩, -⟩ := hres
    intro h
    have := ha.2.symm.trans hcap.2
    rw [h] at this
    rw [← this] at hlt
    exact absurd hlt (by decide)

/-- **An error of `walk::<Mem>`, to the epilogue** (`Ret`): at 4795 with nothing written since the
return, its first word in RCX and its second's low byte in RAX. -/
theorem ret_err [LanesPin] (hp : PlacedBut 2006 code c.k) (hL : Layout c) (hg : BaseG c it g)
    (hW : Walked c x es stop σ σ' bl own nb tb tb' m1 m) {e : ProverAsm.Model.Execute.ExecError}
    (hw : ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 = .error e)
    (hrun : c.Run' c.x0 (.error e)) (hd : st.data.dmem = m.dmem) (hb1 : Base c 4795 σ' nb tb' st)
    (hP : PoolAt c σ' tb' nb st.data.dmem)
    (hs : HeadSlots c it st.data.dmem)
    (ha : WordAt m.dmem (c.R + BitVec.ofNat 64 1024) 8 a.toNat)
    (hb : WordAt m.dmem (c.R + BitVec.ofNat 64 1032) 8 b.toNat)
    (hcx : st.data.regs.get64 .rcx = a) (hax : st.data.regs.get64 .rax =
      UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 b)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtRetPin c st') st := by
  have hres := hW.res
  rw [hw] at hres
  obtain ⟨bl', eb, rfl, he, hi, ht, hG, hm, y, hk, n, hM, hV, hbl⟩ := hres
  have hE0 : (exE.envAt c.k g st.data).base 0 = c.R - 8#64 := by
    have hR : exE.regions g = baseRegions c :=
      (hg.regions 4795 exERegs [] [] [] [] [] [] 0 [] [] []).trans (List.append_nil _)
    exact Env.base_eq (n := 2456) (by show (exE.regions g)[0]? = _; rw [hR]; rfl)
  have la : (exE.envAt c.k g st.data).load 0 1032 8 = a :=
    (Merge.frame_load (o := 1024) hE0 (v := a.toNat)
      (by show WordAt st.data.dmem _ _ _; rw [hd]; exact ha)).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have lb : (exE.envAt c.k g st.data).load 0 1040 8 = b :=
    (Merge.frame_load (o := 1032) hE0 (v := b.toNat)
      (by show WordAt st.data.dmem _ _ _; rw [hd]; exact hb)).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  refine (err_exit hp hL hg hb1 hP hs (fun p hp ↦ ?_)
    (LoopEntry.disjoint_append_iff.mp hW.back.disj).1 hrun (hd ▸ he) (hd ▸ hi) (hd ▸ ht)
    (hd ▸ hG) (hd ▸ hM) (hd ▸ hV) (fun h ↦ hd ▸ (hW.lanes h).form he) hbl)
  simp only [exERegs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact hcx.trans la.symm
  · refine hax.trans ?_
    show _ = UnOp.apply _ _ (UnOp.apply _ _ ((exE.envAt c.k g st.data).load 0 1040 8))
    rw [lb]

/-- The `Run`'s words at a state `y`: `pc`, `fp`, `next_free`, the streams' count. -/
theorem run_words {d : DataMem} {y : WalkState GPow}
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads y es bl tb (c.virt d)) :
    wordOf d (c.ra + 272#64) 4 = y.2.1.pc ∧ wordOf d (c.ra + 272#64 + 4#64) 4 = y.2.1.fp ∧
      wordOf d (c.ra + 280#64) 4 = y.2.1.nextFree ∧
      wordOf d (c.ra + 16#64) 8 = y.2.1.streams.size := by
  obtain ⟨_, _, _, _, _, _, _, _, hR, _⟩ := h.objs
  refine ⟨hR.pc.2, ?_, hR.nextFree.2, hR.streams.2.2.1.2⟩
  rw [BitVec.add_assoc]
  exact hR.fp.2

end

/-- A word of the `Run` in the ghosts of a template. -/
theorem run_ghost {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {j o : Nat}
    (hA : At2 c.k c.m0 frameSize (Out c) NoH B P g st c.rel)
    (h4 : (B.envAt c.k g st.data).base 4 = c.ra) (hw : (⟨4, o, 8, .var j⟩ : Write) ∈ B.words) :
    WordAt st.data.dmem (c.ra + BitVec.ofNat 64 o) 8 (g j).toNat :=
  wordAt_of_kword fun i hi ↦ by
    have hi' : i < 8 := by simpa using hi
    have hk := sc_known hA hw hi'
    rw [List.getElem_map, List.getElem_range, BitVec.add_assoc, ← BitVec.ofNat_add, ← h4]
    exact hk

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
