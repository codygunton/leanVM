module

public import ProverX64V3Clmul.Execute.ErrNew.Kit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Execute.ErrNew.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecErrorNew

/-!
# `ExecError::new`'s site lookup (x86-64)

`Program::site_at(pc)` up to the site's `String`: from the entry (`entry_step`) through the
program's header (`hdr_step`), the line (`line_step`) and `fn_at`'s loops (`loopL_run`,
`loopN_run`) to the call of `format_inner` (cut `fmt`), the call of `malloc` (cut `mal`) or the
empty name's `String` (cut `str`). The memory these read is the entry's (`mk_ro`, `mk_ro'`): the
program's sites (`SitesAt`), whose bytes the precondition puts off the stack and none of the
runtime's (`SitesOff`). Each step is stated as `Reach`: the cut reaches the end, given that the
cuts it goes to do.

The name a path ends with is `NameOk`: `<unknown fn>`, or the name of one of the program's
functions. Which one does not matter: `ExecErrorNewSpec` states the error's site `String`, not
its text.
-/

namespace ProverX64V3Clmul.Execute.ErrNew

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute (unknownFnLabel)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub toNat_off cZero cZero_spec)
open ProverX64V3Clmul.Execute.ExecErrorNew (code)

set_option Elab.async false

public section

/-! ## The walks -/

@[expose] public section

sym_walk wEntry := run code (jumpTable code) [12] entry.i entry.S
sym_walk wHdr := run code (jumpTable code) [14, 57] hdr.i hdr.S
sym_walk wLine := run code (jumpTable code) [57, 41, 32] line.i line.S
sym_walk wLoopL := run code (jumpTable code) [41, 32] loopL.i loopL.S
sym_walk wNoLine := run code (jumpTable code) [86, 71] noLine.i noLine.S
sym_walk wLoopN := run code (jumpTable code) [86, 71, 96] loopN.i loopN.S

end

/-! ## Loads -/

section
variable [Host] {E : RunCfg} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **A word of the program's header**, region 4 at `RSI + 32`, its bytes the entry's. -/
theorem hdr_ld (hpre : Pre E rt S σ0 m0) {env : Env} (hb : env.base 4 = reg m0 .rsi + 32#64)
    (he : ∀ {a}, RoByte E σ0 S m0 a → env.mem0.get? a = m0.dmem.get? a) {o v : Nat}
    (ho : o + 8 ≤ 40) (hw : WordAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 (32 + o)) 8 v) :
    env.load 4 o 8 = BitVec.ofNat 64 v := by
  obtain ⟨_, _, _, _, -, -, -, -, hhro, -⟩ := sites_parts hpre
  exact load_of hb (fun j hj ↦ he (hhro j hj)) ho
    (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hw)

/-- **A word of entry `i` of the functions**, region 4 at `fp + 32 i`, its bytes the entry's. -/
theorem ent_ld (hpre : Pre E rt S σ0 m0) {fp fl i : Nat} (hf : Fns m0 fp fl) (hi : i < fl)
    {env : Env} (hb : env.base 4 = BitVec.ofNat 64 (fp + 32 * i))
    (he : ∀ {a}, RoByte E σ0 S m0 a → env.mem0.get? a = m0.dmem.get? a) {o v : Nat}
    (ho : o + 8 ≤ 32) (hw : WordAt m0.dmem (BitVec.ofNat 64 (fp + 32 * i + o)) 8 v) :
    env.load 4 o 8 = BitVec.ofNat 64 v :=
  load_of hb (fun j hj ↦ he ((entry_facts hpre hf hi).2 j hj)) ho
    (by rw [← BitVec.ofNat_add]; exact hw)

omit [Host] in
/-- **The next entry**: past entry `i`, not the last, entry `i + 1`, `32` bytes fewer left. -/
theorem loop_next {fp fl i : Nat} (hi : i < fl) {x22 x23 : BitVec 64}
    (h22 : x22 = BitVec.ofNat 64 (fp + 32 * i)) (h23 : x23.toNat = 32 * (fl - i))
    (hne : x23.toNat ≠ 32) :
    i + 1 < fl ∧ x22 + 32#64 = BitVec.ofNat 64 (fp + 32 * (i + 1)) ∧
      x23.toNat - 32 = 32 * (fl - (i + 1)) := by
  refine ⟨by omega, ?_, by omega⟩
  rw [h22, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add,
    show fp + 32 * i + 32 = fp + 32 * (i + 1) by omega]

/-- A pointer `32` bytes into region 4. -/
theorem ptr432 {env : Env} : (Sym.ptr 4 32).eval env = env.base 4 + 32#64 := by
  show env.base 4 + BitVec.ofInt 64 32 = _
  rw [show BitVec.ofInt 64 32 = 32#64 by decide]

end

section
variable [Host] {E : RunCfg} {Stp : MachineState → Prop} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}
    {k : Nat}

/-! ## The entry -/

/-- **The entry's walk** to `cmp 64(%rsi)` (`hdr`): the frame's pushes; region 4 the program's 40
bytes from `32`. -/
theorem entry_step (hp : Placed code k) (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S) :
    Eventually (E.tr)
      (fun st ↦ ∃ g, At2 k m0 fsz (Out σ0 S m0) NoH hdr (P0 rt σ0 m0) g st (rtRel σ0.own)) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hE hpre hS
  obtain ⟨fp, fl, lp, ll, -, -, -, hnh, hhro, -⟩ := sites_parts hpre
  have he : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  refine At2.walkE hE hp hA (cut_in hE hpre hS ((entry_regions m0).trans (List.append_nil _).symm) (by decide)
      (by decide) (by decide) _ more0) (cuts := [12]) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let g' := gOf [(20, .bin .add .W64 (.var 4) (.lit 32))] (entry.envAt k (g0 m0) m0)
  have h20 : g' 20 = reg m0 .rsi + 32#64 := by
    show BinOp.apply .add .W64 (g0 m0 Reg64.rsi.idx) (BitVec.ofNat 64 32) = _
    rw [hA.fixed.regs .rsi]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  have hreg : hdr.regions g' = frameRs m0 ++ [] ++ [(reg m0 .rsi + 32#64, 40)] := by
    unfold hdr
    rw [mk_regions_of (fixed_gOf (env := entry.envAt k (g0 m0) m0) rfl hA.fixed
      (σ := [(20, .bin .add .W64 (.var 4) (.lit 32))]) (by decide))
      (show g' 18 = _ from g0_18 m0) (show g' 19 = _ from g0_19 m0)]
    show frameRs m0 ++ [(g' 20, 40)] = _
    rw [h20]
    rfl
  have h0 : (entry.envAt k (g0 m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 144, 152) := by
    rw [he]; rfl
  refine .done _ ⟨g', hA.next (B := hdr) hm hpc (σ := [(20, .bin .add .W64 (.var 4) (.lit 32))])
    (p := 4) (lim := [(0, 96, 144)])
    (by decide +kernel)
    (fresh_ro hpre hS hreg (by decide) rfl (fun j hj ↦ RoByte.mapped hA hm (hhro j hj)) hnh
      (by decide) hhro)
    (fun q hq ↦ ?_) (fun q hq ↦ by cases hq)
    (fun a h ↦ .inl (covered_all (ex := []) (l := entry.dirty ++ [(0, 96, 144)]) (fun _ _ ↦ rfl)
      (by decide +kernel) (h.elim id False.elim)))
    (P0.step (g := g0 m0) hpre hS ⟨hA.p, hpre.pre.1.2.1, hpre.pre.1.2.2.2.2.1, HoleKept.refl _⟩ hm hA.wf rfl rfl h0
      (lim := [(0, 96, 144)]) (by decide +kernel) (by decide))⟩
  simp only [hdr, mk, List.mem_singleton] at hq
  subst hq
  have hb4 : (hdr.envAt k g' st'.data).base 4 = reg m0 .rsi + 32#64 :=
    Env.base_eq (n := 40) (show (hdr.regions g')[4]? = some (reg m0 .rsi + 32#64, 40) by
      rw [hreg]; rfl)
  show g0 m0 Reg64.rsi.idx = _
  rw [hb4, hA.fixed.regs .rsi]
  exact (add_32_sub _).symm

/-! ## The header and the line -/

/-- **`pc < src_lines.len()`?** From `hdr`: the line (`line`) or none (`noLine`). -/
theorem hdr_step (hp : Placed code k) (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S)
    (hline : Reach Stp E rt S σ0 m0 k line (LineP E rt S σ0 m0)) (hno : Reach Stp E rt S σ0 m0 k noLine (P0 rt σ0 m0)) :
    Reach Stp E rt S σ0 m0 k hdr (P0 rt σ0 m0) := by
  intro g st hA
  obtain ⟨fp, fl, lp, ll, hfns, hlp, hll, hnh, hhro, -, -, -, hml, hnl, hlro, -⟩ := sites_parts hpre
  have hb4 : (hdr.envAt k g st.data).base 4 = reg m0 .rsi + 32#64 := hdr_base hA rfl
  have h20 : g 20 = reg m0 .rsi + 32#64 :=
    (Env.base_eq (env := hdr.envAt k g st.data) (n := 40) rfl).symm.trans hb4
  have h0 := mk_h0 hA
  obtain ⟨h18, h19⟩ := mk_slots hA
  refine At2.walkE hE hp hA (cut_in hE hpre hS (mk_regions hA) (by decide) (by decide)
      (by decide) _ (more1 (by decide) (by rw [h20]; exact hhro))) (cuts := [14, 57])
      (jt := jumpTable code) wHdr ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no line: `noLine`
    refine hno _ _ (step_to (B := noLine) hA hm hpc (σ := []) (p := 5) (lim := []) (by decide +kernel)
      (fresh2_none (by decide)) (fun q hq ↦ ?_) rfl (by decide +kernel)
      (P0.step (g := g) hpre hS hA.p hm hA.wf rfl rfl h0 (lim := []) (by decide +kernel)
        (by decide)))
    simp only [noLine, mk, List.mem_singleton] at hq
    subst hq
    exact alias4 rfl (hA.fixed.regs .rsi) h20
  · -- the line: `line`, region 5 its `u32`
    have hro' : ∀ {a}, RoByte E σ0 S m0 a → st'.data.dmem.get? a = m0.dmem.get? a :=
      fun ha ↦ mk_ro' hpre hS hA hm (lim := []) (by decide +kernel) (by decide) ha
    have hro0 : ∀ {a}, RoByte E σ0 S m0 a → (hdr.envAt k g st.data).mem0.get? a = m0.dmem.get? a :=
      fun ha ↦ mk_ro hpre hS hA ha
    have hl32 : (hdr.envAt k g st.data).load 4 32 8 = BitVec.ofNat 64 ll :=
      hdr_ld hpre hb4 hro0 (by decide) hll
    have hl24 : (hdr.envAt k g st.data).load 4 24 8 = BitVec.ofNat 64 lp :=
      hdr_ld hpre hb4 hro0 (by decide) hlp
    have hll64 : ll < 2 ^ 64 := LoopEnv.lt_of_wordAt hll
    have hpc' : (g 3).toNat % 2 ^ 32 < ll := by
      have hle : ¬(((Sym.load 4 32 8).eval (hdr.envAt k g st.data)).toNat ≤
          (pcS.eval (hdr.envAt k g st.data)).toNat) := fun h ↦
        absurd ((ule_of hc.1).trans (decide_eq_true h)) Bool.false_ne_true
      change ¬(((hdr.envAt k g st.data).load 4 32 8).toNat ≤ (pcS.eval (hdr.envAt k g st.data)).toNat)
        at hle
      rw [hl32, pcS_eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hll64] at hle
      exact Nat.lt_of_not_le hle
    have hlp64 : lp < 2 ^ 64 := LoopEnv.lt_of_wordAt hlp
    have hnl' : lp + 4 * ll ≤ 2 ^ 64 := by
      unfold NoWrap at hnl; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlp64] at hnl
    have hA21 : lineA.eval (hdr.envAt k g st.data) =
        BitVec.ofNat 64 lp + BitVec.ofNat 64 (4 * ((g 3).toNat % 2 ^ 32)) := lineA_eval hl24
    let g' := gOf [(21, lineA)] (hdr.envAt k g st.data)
    have h21 : g' 21 = BitVec.ofNat 64 lp + BitVec.ofNat 64 (4 * ((g 3).toNat % 2 ^ 32)) := hA21
    have hlro' : ∀ j < 4, RoByte E σ0 S m0 (g' 21 + BitVec.ofNat 64 j) := fun j hj ↦ by
      rw [h21, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hlro (4 * ((g 3).toNat % 2 ^ 32) + j) (by omega)
    have hnw : NoWrap (g' 21) 4 := by
      unfold NoWrap
      rw [h21, toNat_add_ofNat _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlp64]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlp64]
      omega
    have hreg : line.regions g' = frameRs m0 ++ [(reg m0 .rsi + 32#64, 40)] ++ [(g' 21, 4)] := by
      unfold line
      rw [edge_regions (c := hdr) hA.fixed h18 h19 (σ := [(21, lineA)]) (by decide) rfl rfl]
      show frameRs m0 ++ [(g 20, 40), (g' 21, 4)] = _
      rw [h20]
      rfl
    refine hline _ _ (step_to (B := line) hA hm hpc (σ := [(21, lineA)]) (p := 5) (lim := [])
      (by decide +kernel)
      (fresh_ro hpre hS hreg (fun r hr _ ↦ by
          simp only [List.length_cons, List.length_nil] at hr
          show r ∈ [1, 2, 3, 4, 5]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          omega) rfl (fun j hj ↦ RoByte.mapped hA hm (hlro' j hj)) hnw (by decide) hlro')
      (fun q hq ↦ ?_) rfl (by decide +kernel)
      ⟨P0.step (g := g) hpre hS hA.p hm hA.wf rfl rfl h0 (lim := []) (by decide +kernel)
        (by decide), hlro'⟩)
    simp only [line, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact alias4 rfl (hA.fixed.regs .rsi) h20
    · show lineA.eval (line.envAt k g' st'.data) = (line.envAt k g' st'.data).base 5 +
        BitVec.ofInt 64 0
      have hb5 : (line.envAt k g' st'.data).base 5 = g' 21 := Env.base_eq (n := 4) rfl
      have hb4' : (line.envAt k g' st'.data).base 4 = reg m0 .rsi + 32#64 :=
        (Env.base_eq (n := 40) rfl).trans h20
      rw [hb5, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h21,
        lineA_eval (hdr_ld hpre hb4' hro' (by decide) hlp)]
      rfl

/-- **The line's `u32`**: `0` to `noLine`; else `fn_at`'s loop (`loopL`), or `<unknown fn>` for a
program without functions (`fmt`). -/
theorem line_step (hp : Placed code k) (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S)
    (hno : Reach Stp E rt S σ0 m0 k noLine (P0 rt σ0 m0)) (hfmt : Reach Stp E rt S σ0 m0 k fmt (NameP rt σ0 m0))
    (hloop : Reach Stp E rt S σ0 m0 k loopL (LoopP rt σ0 m0)) :
    Reach Stp E rt S σ0 m0 k line (LineP E rt S σ0 m0) := by
  intro g st hA
  obtain ⟨fp, fl, lp, ll, hfns, -, -, -, hhro, -, -, hfro, -⟩ := sites_parts hpre
  have hb4 : (line.envAt k g st.data).base 4 = reg m0 .rsi + 32#64 := hdr_base hA rfl
  have h20 : g 20 = reg m0 .rsi + 32#64 :=
    (Env.base_eq (env := line.envAt k g st.data) (n := 40) rfl).symm.trans hb4
  have h0 := mk_h0 hA
  have hro0 : ∀ {a}, RoByte E σ0 S m0 a → (line.envAt k g st.data).mem0.get? a = m0.dmem.get? a :=
    fun ha ↦ mk_ro hpre hS hA ha
  have hl0 : (line.envAt k g st.data).load 4 0 8 = BitVec.ofNat 64 fp :=
    hdr_ld hpre hb4 hro0 (by decide) hfns.1
  have hl8 : (line.envAt k g st.data).load 4 8 8 = BitVec.ofNat 64 fl :=
    hdr_ld hpre hb4 hro0 (by decide) hfns.2
  refine At2.walkE hE hp hA (cut_in hE hpre hS (mk_regions hA) (by decide) (by decide)
      (by decide) _ (more2 (by decide) (by decide) (by rw [h20]; exact hhro) hA.p.2)) (cuts := [57, 41, 32])
      (jt := jumpTable code) wLine
    ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the line `0`: `noLine`
    refine hno _ _ (step_to (B := noLine) hA hm hpc (σ := []) (p := 5) (lim := []) (by decide +kernel)
      (fresh2_none (by decide)) (fun q hq ↦ ?_) rfl (by decide +kernel)
      (P0.step (g := g) hpre hS hA.p.1 hm hA.wf rfl rfl h0 (lim := []) (by decide +kernel)
        (by decide)))
    simp only [noLine, mk, List.mem_singleton] at hq
    subst hq
    exact alias4 rfl (hA.fixed.regs .rsi) h20
  · -- no functions: `<unknown fn>`
    exact hfmt _ _ (step_to (B := fmt) hA hm hpc (σ := [(24, .label unknownFnLabel), (25, .lit 12)]) (p := 4)
      (lim := [(0, 20, 24)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq ↦ by cases hq) rfl (by decide +kernel)
      ⟨P0.step (g := g) hpre hS hA.p.1 hm hA.wf rfl rfl h0 (lim := [(0, 20, 24)])
        (by decide +kernel) (by decide), .inl ⟨rfl, rfl⟩⟩)
  · -- `fn_at`'s loop from entry `0`
    have hfl0 : fl ≠ 0 := fun h ↦ absurd ((cZero_spec (x := .load 4 8 8) hc.1).trans
      (decide_eq_true (show (Sym.load 4 8 8).eval (line.envAt k g st.data) = 0#64 by
        show (line.envAt k g st.data).load 4 8 8 = _
        rw [hl8, h]))) Bool.false_ne_true
    obtain ⟨hfp64, -, hfro', -⟩ := fns_parts hpre hfns
    have hfl64 : 32 * fl < 2 ^ 64 := fns_lt hpre hfro'
    have h22 : gOf [(22, .load 4 0 8), (23, .bin .shl .W64 (.load 4 8 8) (.lit 5))] (line.envAt k g st.data) 22 =
        BitVec.ofNat 64 (fp + 32 * 0) := by
      show (line.envAt k g st.data).load 4 0 8 = _
      rw [hl0, Nat.mul_zero, Nat.add_zero]
    have h23 : (gOf [(22, .load 4 0 8), (23, .bin .shl .W64 (.load 4 8 8) (.lit 5))]
        (line.envAt k g st.data) 23).toNat = 32 * (fl - 0) := by
      show ((Sym.bin .shl .W64 (.load 4 8 8) (.lit 5)).eval (line.envAt k g st.data)).toNat = _
      have hfl' : ((Sym.load 4 8 8).eval (line.envAt k g st.data)).toNat = fl := by
        show ((line.envAt k g st.data).load 4 8 8).toNat = fl
        rw [hl8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [shl5_toNat (env := line.envAt k g st.data) (x := .load 4 8 8) (by rw [hfl']; exact hfl64), hfl',
        Nat.sub_zero]
    obtain ⟨h18, h19⟩ := mk_slots hA
    refine hloop _ _ (step_to (B := loopL) hA hm hpc (σ := [(22, .load 4 0 8),
      (23, .bin .shl .W64 (.load 4 8 8) (.lit 5))]) (p := 4) (lim := [(0, 20, 24)])
      (by decide +kernel) ?_ (fun q hq ↦ by cases hq) rfl (by decide +kernel)
      ⟨P0.step (g := g) hpre hS hA.p.1 hm hA.wf rfl rfl h0 (lim := [(0, 20, 24)])
        (by decide +kernel) (by decide), fp, fl, 0, hfns, Nat.pos_of_ne_zero hfl0, h22, h23⟩)
    obtain ⟨hnw, hro⟩ := entry_facts hpre hfns (Nat.pos_of_ne_zero hfl0)
    refine fresh_ro hpre hS (pre := []) ?_ (by decide) rfl
      (fun j hj ↦ RoByte.mapped hA hm (hro j hj)) hnw (by decide) hro
    unfold loopL
    rw [edge_regions (c := line) hA.fixed h18 h19 (σ := [(22, .load 4 0 8),
      (23, .bin .shl .W64 (.load 4 8 8) (.lit 5))]) (by decide) rfl rfl]
    show frameRs m0 ++ [(gOf [(22, .load 4 0 8), (23, .bin .shl .W64 (.load 4 8 8) (.lit 5))]
        (line.envAt k g st.data) 22, 32)] = _
    rw [h22]
    rfl

/-! ## `fn_at`'s loop after a line -/

/-- **A step of `fn_at`'s loop**, `n + 1` entries left, given the loop with `n` left. -/
theorem loopL_succ (hp : Placed code k) (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S)
    (hfmt : Reach Stp E rt S σ0 m0 k fmt (NameP rt σ0 m0)) {n : Nat}
    (ih : ∀ g st, At2 k m0 fsz (Out σ0 S m0) NoH loopL (LoopP rt σ0 m0) g st (rtRel σ0.own) →
      (g 23).toNat = 32 * n → Eventually (E.tr) (Done Stp rt S σ0 m0) st)
    (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 fsz (Out σ0 S m0) NoH loopL (LoopP rt σ0 m0) g st (rtRel σ0.own))
    (h23n : (g 23).toNat = 32 * (n + 1)) : Eventually (E.tr) (Done Stp rt S σ0 m0) st := by
  obtain ⟨hP0, fp, fl, i, hfns, hi, h22, h23⟩ := hA.p
  have h0 := mk_h0 hA
  obtain ⟨h18, h19⟩ := mk_slots hA
  have hb4 : (loopL.envAt k g st.data).base 4 = BitVec.ofNat 64 (fp + 32 * i) :=
    (Env.base_eq (n := 32) rfl).trans h22
  have hro0 : ∀ {a}, RoByte E σ0 S m0 a → (loopL.envAt k g st.data).mem0.get? a = m0.dmem.get? a :=
    fun ha ↦ mk_ro hpre hS hA ha
  -- `<unknown fn>`
  have hfmtU : ∀ {S' : SState} {st' : MachineState}, Match (loopL.envAt k g st.data) S' st'.data →
      st'.pc = Host.addrOf (k + fmt.i) →
      edgeOk2 [(24, .label unknownFnLabel), (25, .lit 12)] loopL fmt 4 S' [] = true →
      writesWithin S' [] = true →
      Eventually (E.tr) (Done Stp rt S σ0 m0) st' := fun hm hpc hok hw ↦
    hfmt _ _ (step_to (B := fmt) hA hm hpc hok (fresh2_none (by decide)) (fun q hq ↦ by cases hq) rfl
      (by decide +kernel)
      ⟨P0.step (g := g) hpre hS hP0 hm hA.wf rfl rfl h0 (lim := []) hw (by decide),
        .inl ⟨rfl, rfl⟩⟩)
  -- the next entry
  have hnext : ∀ {S' : SState} {st' : MachineState}, Match (loopL.envAt k g st.data) S' st'.data →
      st'.pc = Host.addrOf (k + loopL.i) →
      edgeOk2 [(22, .ptr 4 32), (23, .bin .add .W64 (.lit 18446744073709551584) (.var 23))]
        loopL loopL 4 S' [] = true → writesWithin S' [] = true → (g 23).toNat ≠ 32 →
      Eventually (E.tr) (Done Stp rt S σ0 m0) st' := fun {S'} {st'} hm hpc hok hw hne ↦ by
    obtain ⟨hi1, h22', h23'⟩ := loop_next hi h22 h23 hne
    have e22 : gOf [(22, .ptr 4 32), (23, .bin .add .W64 (.lit 18446744073709551584) (.var 23))]
        (loopL.envAt k g st.data) 22 = BitVec.ofNat 64 (fp + 32 * (i + 1)) := by
      show (Sym.ptr 4 32).eval (loopL.envAt k g st.data) = _
      rw [ptr432, Env.base_eq (n := 32) rfl]
      exact h22'
    have e23 : (gOf [(22, .ptr 4 32), (23, .bin .add .W64 (.lit 18446744073709551584) (.var 23))]
        (loopL.envAt k g st.data) 23).toNat = 32 * n := by
      show ((Sym.bin .add .W64 (.lit 18446744073709551584) (.var 23)).eval
        (loopL.envAt k g st.data)).toNat = _
      rw [addm32_toNat (env := loopL.envAt k g st.data) (x := .var 23) (by show 32 ≤ (g 23).toNat; omega)]
      show (g 23).toNat - 32 = _
      omega
    obtain ⟨hnw, hro⟩ := entry_facts hpre hfns hi1
    refine ih _ _ (step_to (B := loopL) hA hm hpc hok ?_ (fun q hq ↦ by cases hq) rfl (by decide +kernel)
      ⟨P0.step (g := g) hpre hS hP0 hm hA.wf rfl rfl h0 (lim := []) hw (by decide),
        fp, fl, i + 1, hfns, hi1, e22, by omega⟩) e23
    refine fresh_ro hpre hS (pre := []) ?_ (by decide) rfl
      (fun j hj ↦ RoByte.mapped hA hm (hro j hj)) hnw (by decide) hro
    refine (edge_regions (c := loopL) hA.fixed h18 h19
      (σ := [(22, .ptr 4 32), (23, .bin .add .W64 (.lit 18446744073709551584) (.var 23))])
      (by decide) rfl rfl).trans ?_
    show frameRs m0 ++ [(gOf [(22, .ptr 4 32), (23, .bin .add .W64 (.lit 18446744073709551584) (.var 23))]
        (loopL.envAt k g st.data) 22, 32)] = _
    rw [e22]
    rfl
  obtain ⟨sp, sl, hsp, hsl⟩ := (fns_parts hpre hfns).2.2.2 i hi
  refine At2.walkE hE hp hA (cut_in hE hpre hS (mk_regions hA) (by decide) (by decide)
      (by decide) _ (more1 (by decide) (by rw [h22]; exact (entry_facts hpre hfns hi).2))) (cuts := [41, 32])
      (jt := jumpTable code) wLoopL
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ hfmtU hm hpc (by decide +kernel) (by decide +kernel),
      fun st' ⟨hm, hc, hpc⟩ ↦ hnext hm hpc (by decide +kernel) (by decide +kernel)
        (fun h ↦ absurd ((sub32_of hc.1).trans (decide_eq_true h)) Bool.false_ne_true),
      fun st' ⟨hm, hc, hpc⟩ ↦ hfmtU hm hpc (by decide +kernel) (by decide +kernel),
      fun st' ⟨hm, hc, hpc⟩ ↦ hnext hm hpc (by decide +kernel) (by decide +kernel)
        (fun h ↦ absurd ((sub32_of hc.1).trans (decide_eq_true h)) Bool.false_ne_true),
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  -- the function whose range holds `pc`: its name
  have hl8 : (loopL.envAt k g st.data).load 4 8 8 = BitVec.ofNat 64 sp :=
    ent_ld hpre hfns hi hb4 hro0 (by decide) hsp
  have hl16 : (loopL.envAt k g st.data).load 4 16 8 = BitVec.ofNat 64 sl :=
    ent_ld hpre hfns hi hb4 hro0 (by decide) hsl
  exact hfmt _ _ (step_to (B := fmt) hA hm hpc (σ := [(24, .load 4 8 8), (25, .load 4 16 8)]) (p := 4)
    (lim := []) (by decide +kernel) (fresh2_none (by decide)) (fun q hq ↦ by cases hq) rfl
    (by decide +kernel)
    ⟨P0.step (g := g) hpre hS hP0 hm hA.wf rfl rfl h0 (lim := []) (by decide +kernel)
      (by decide), .inr ⟨fp, fl, i, sp, sl, hfns, hi, hsp, hsl, hl8, hl16⟩⟩)

/-- **`fn_at`'s loop on the line's path**: `format_inner`'s arguments (`fmt`), the name of the
function whose range holds `pc` or `<unknown fn>`. By induction on the entries left. -/
theorem loopL_run (hp : Placed code k) (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S)
    (hfmt : Reach Stp E rt S σ0 m0 k fmt (NameP rt σ0 m0)) :
    Reach Stp E rt S σ0 m0 k loopL (LoopP rt σ0 m0) := by
  suffices h : ∀ n g st, At2 k m0 fsz (Out σ0 S m0) NoH loopL (LoopP rt σ0 m0) g st (rtRel σ0.own) →
      (g 23).toNat = 32 * n → Eventually (E.tr) (Done Stp rt S σ0 m0) st from
    fun g st hA ↦ by
      obtain ⟨-, fp, fl, i, -, -, -, h23⟩ := hA.p
      exact h _ g st hA h23
  intro n
  induction n with
  | zero =>
    intro g st hA h23
    obtain ⟨-, fp, fl, i, -, hi, -, h23'⟩ := hA.p
    exact absurd h23 (by omega)
  | succ n ih => exact loopL_succ hp hE hpre hS hfmt ih

/-! ## No line -/

/-- **No line**: `fn_at`'s loop (`loopN`), or `<unknown fn>` for a program without functions
(`mal`). -/
theorem noLine_step (hp : Placed code k) (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S)
    (hmal : Reach Stp E rt S σ0 m0 k mal (MalP rt σ0 m0))
    (hloop : Reach Stp E rt S σ0 m0 k loopN (LoopP rt σ0 m0)) :
    Reach Stp E rt S σ0 m0 k noLine (P0 rt σ0 m0) := by
  intro g st hA
  obtain ⟨fp, fl, lp, ll, hfns, -, -, -, hhro, -, -, hfro, -⟩ := sites_parts hpre
  have hb4 : (noLine.envAt k g st.data).base 4 = reg m0 .rsi + 32#64 := hdr_base hA rfl
  have h20 : g 20 = reg m0 .rsi + 32#64 :=
    (Env.base_eq (env := noLine.envAt k g st.data) (n := 40) rfl).symm.trans hb4
  have h0 := mk_h0 hA
  have hro0 : ∀ {a}, RoByte E σ0 S m0 a → (noLine.envAt k g st.data).mem0.get? a = m0.dmem.get? a :=
    fun ha ↦ mk_ro hpre hS hA ha
  have hl0 : (noLine.envAt k g st.data).load 4 0 8 = BitVec.ofNat 64 fp :=
    hdr_ld hpre hb4 hro0 (by decide) hfns.1
  have hl8 : (noLine.envAt k g st.data).load 4 8 8 = BitVec.ofNat 64 fl :=
    hdr_ld hpre hb4 hro0 (by decide) hfns.2
  refine At2.walkE hE hp hA (cut_in hE hpre hS (mk_regions hA) (by decide) (by decide)
      (by decide) _ (more1 (by decide) (by rw [h20]; exact hhro))) (cuts := [86, 71]) (jt := jumpTable code) wNoLine
    ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no functions: `<unknown fn>`
    exact hmal _ _ (step_to (B := mal) hA hm hpc (σ := [(24, .label unknownFnLabel), (25, .lit 12)]) (p := 4)
      (lim := []) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq ↦ by cases hq) rfl (by decide +kernel)
      ⟨⟨P0.step (g := g) hpre hS hA.p hm hA.wf rfl rfl h0 (lim := []) (by decide +kernel)
        (by decide), .inl ⟨rfl, rfl⟩⟩, show (12#64 : BitVec 64) ≠ 0 by decide⟩)
  · -- `fn_at`'s loop from entry `0`
    have hfl0 : fl ≠ 0 := fun h ↦ absurd ((cZero_spec (x := .load 4 8 8) hc.1).trans
      (decide_eq_true (show (Sym.load 4 8 8).eval (noLine.envAt k g st.data) = 0#64 by
        show (noLine.envAt k g st.data).load 4 8 8 = _
        rw [hl8, h]))) Bool.false_ne_true
    obtain ⟨hfp64, -, hfro', -⟩ := fns_parts hpre hfns
    have hfl64 : 32 * fl < 2 ^ 64 := fns_lt hpre hfro'
    have h22 : gOf [(22, .load 4 0 8), (23, .bin .shl .W64 (.load 4 8 8) (.lit 5))] (noLine.envAt k g st.data) 22 =
        BitVec.ofNat 64 (fp + 32 * 0) := by
      show (noLine.envAt k g st.data).load 4 0 8 = _
      rw [hl0, Nat.mul_zero, Nat.add_zero]
    have h23 : (gOf [(22, .load 4 0 8), (23, .bin .shl .W64 (.load 4 8 8) (.lit 5))]
        (noLine.envAt k g st.data) 23).toNat = 32 * (fl - 0) := by
      show ((Sym.bin .shl .W64 (.load 4 8 8) (.lit 5)).eval (noLine.envAt k g st.data)).toNat = _
      have hfl' : ((Sym.load 4 8 8).eval (noLine.envAt k g st.data)).toNat = fl := by
        show ((noLine.envAt k g st.data).load 4 8 8).toNat = fl
        rw [hl8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [shl5_toNat (env := noLine.envAt k g st.data) (x := .load 4 8 8) (by rw [hfl']; exact hfl64),
        hfl', Nat.sub_zero]
    obtain ⟨h18, h19⟩ := mk_slots hA
    refine hloop _ _ (step_to (B := loopN) hA hm hpc (σ := [(22, .load 4 0 8),
      (23, .bin .shl .W64 (.load 4 8 8) (.lit 5))]) (p := 4) (lim := [])
      (by decide +kernel) ?_ (fun q hq ↦ by cases hq) rfl (by decide +kernel)
      ⟨P0.step (g := g) hpre hS hA.p hm hA.wf rfl rfl h0 (lim := []) (by decide +kernel)
        (by decide), fp, fl, 0, hfns, Nat.pos_of_ne_zero hfl0, h22, h23⟩)
    obtain ⟨hnw, hro⟩ := entry_facts hpre hfns (Nat.pos_of_ne_zero hfl0)
    refine fresh_ro hpre hS (pre := []) ?_ (by decide) rfl
      (fun j hj ↦ RoByte.mapped hA hm (hro j hj)) hnw (by decide) hro
    unfold loopN
    rw [edge_regions (c := noLine) hA.fixed h18 h19 (σ := [(22, .load 4 0 8),
      (23, .bin .shl .W64 (.load 4 8 8) (.lit 5))]) (by decide) rfl rfl]
    show frameRs m0 ++ [(gOf [(22, .load 4 0 8), (23, .bin .shl .W64 (.load 4 8 8) (.lit 5))]
        (noLine.envAt k g st.data) 22, 32)] = _
    rw [h22]
    rfl

omit [Host] in
/-- A sign test that says negative. -/
theorem sign_neg {x : BitVec 64} (h : (!(low .W64 (BinOp.apply .and .W64 x x)).msb) = false) : 2 ^ 63 ≤ x.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, BitVec.msb_eq_decide] at h
  simpa using h

/-- **A step of `fn_at`'s loop**, `n + 1` entries left, given the loop with `n` left. -/
theorem loopN_succ (hp : Placed code k) (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S)
    (hmal : Reach Stp E rt S σ0 m0 k mal (MalP rt σ0 m0))
    (hstr : Reach Stp E rt S σ0 m0 k str (StrP rt σ0 S m0 25 26)) {n : Nat}
    (ih : ∀ g st, At2 k m0 fsz (Out σ0 S m0) NoH loopN (LoopP rt σ0 m0) g st (rtRel σ0.own) →
      (g 23).toNat = 32 * n → Eventually (E.tr) (Done Stp rt S σ0 m0) st)
    (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 fsz (Out σ0 S m0) NoH loopN (LoopP rt σ0 m0) g st (rtRel σ0.own))
    (h23n : (g 23).toNat = 32 * (n + 1)) : Eventually (E.tr) (Done Stp rt S σ0 m0) st := by
  obtain ⟨hP0, fp, fl, i, hfns, hi, h22, h23⟩ := hA.p
  have h0 := mk_h0 hA
  obtain ⟨h18, h19⟩ := mk_slots hA
  have hb4 : (loopN.envAt k g st.data).base 4 = BitVec.ofNat 64 (fp + 32 * i) :=
    (Env.base_eq (n := 32) rfl).trans h22
  have hro0 : ∀ {a}, RoByte E σ0 S m0 a → (loopN.envAt k g st.data).mem0.get? a = m0.dmem.get? a :=
    fun ha ↦ mk_ro hpre hS hA ha
  have hmalU : ∀ {S' : SState} {st' : MachineState}, Match (loopN.envAt k g st.data) S' st'.data →
      st'.pc = Host.addrOf (k + mal.i) →
      edgeOk2 [(24, .label unknownFnLabel), (25, .lit 12)] loopN mal 4 S' [] = true →
      writesWithin S' [] = true →
      Eventually (E.tr) (Done Stp rt S σ0 m0) st' := fun hm hpc hok hw ↦
    hmal _ _ (step_to (B := mal) hA hm hpc hok (fresh2_none (by decide)) (fun q hq ↦ by cases hq) rfl
      (by decide +kernel)
      ⟨⟨P0.step (g := g) hpre hS hP0 hm hA.wf rfl rfl h0 (lim := []) hw (by decide),
        .inl ⟨rfl, rfl⟩⟩, show (12#64 : BitVec 64) ≠ 0 by decide⟩)
  have hnext : ∀ {S' : SState} {st' : MachineState}, Match (loopN.envAt k g st.data) S' st'.data →
      st'.pc = Host.addrOf (k + loopN.i) →
      edgeOk2 [(22, .ptr 4 32), (23, .bin .add .W64 (.lit 18446744073709551584) (.var 23))]
        loopN loopN 4 S' [] = true → writesWithin S' [] = true → (g 23).toNat ≠ 32 →
      Eventually (E.tr) (Done Stp rt S σ0 m0) st' := fun {S'} {st'} hm hpc hok hw hne ↦ by
    obtain ⟨hi1, h22', h23'⟩ := loop_next hi h22 h23 hne
    have e22 : gOf [(22, .ptr 4 32), (23, .bin .add .W64 (.lit 18446744073709551584) (.var 23))]
        (loopN.envAt k g st.data) 22 = BitVec.ofNat 64 (fp + 32 * (i + 1)) := by
      show (Sym.ptr 4 32).eval (loopN.envAt k g st.data) = _
      rw [ptr432, Env.base_eq (n := 32) rfl]
      exact h22'
    have e23 : (gOf [(22, .ptr 4 32), (23, .bin .add .W64 (.lit 18446744073709551584) (.var 23))]
        (loopN.envAt k g st.data) 23).toNat = 32 * n := by
      show ((Sym.bin .add .W64 (.lit 18446744073709551584) (.var 23)).eval
        (loopN.envAt k g st.data)).toNat = _
      rw [addm32_toNat (env := loopN.envAt k g st.data) (x := .var 23) (by show 32 ≤ (g 23).toNat; omega)]
      show (g 23).toNat - 32 = _
      omega
    obtain ⟨hnw, hro⟩ := entry_facts hpre hfns hi1
    refine ih _ _ (step_to (B := loopN) hA hm hpc hok ?_ (fun q hq ↦ by cases hq) rfl (by decide +kernel)
      ⟨P0.step (g := g) hpre hS hP0 hm hA.wf rfl rfl h0 (lim := []) hw (by decide),
        fp, fl, i + 1, hfns, hi1, e22, by omega⟩) e23
    refine fresh_ro hpre hS (pre := []) ?_ (by decide) rfl
      (fun j hj ↦ RoByte.mapped hA hm (hro j hj)) hnw (by decide) hro
    refine (edge_regions (c := loopN) hA.fixed h18 h19
      (σ := [(22, .ptr 4 32), (23, .bin .add .W64 (.lit 18446744073709551584) (.var 23))])
      (by decide) rfl rfl).trans ?_
    show frameRs m0 ++ [(gOf [(22, .ptr 4 32), (23, .bin .add .W64 (.lit 18446744073709551584) (.var 23))]
        (loopN.envAt k g st.data) 22, 32)] = _
    rw [e22]
    rfl
  obtain ⟨sp, sl, hsp, hsl⟩ := (fns_parts hpre hfns).2.2.2 i hi
  have hl8 : (loopN.envAt k g st.data).load 4 8 8 = BitVec.ofNat 64 sp :=
    ent_ld hpre hfns hi hb4 hro0 (by decide) hsp
  have hl16 : (loopN.envAt k g st.data).load 4 16 8 = BitVec.ofNat 64 sl :=
    ent_ld hpre hfns hi hb4 hro0 (by decide) hsl
  have hname : NameOk m0 ((loopN.envAt k g st.data).load 4 8 8)
      ((loopN.envAt k g st.data).load 4 16 8) :=
    .inr ⟨fp, fl, i, sp, sl, hfns, hi, hsp, hsl, hl8, hl16⟩
  refine At2.walkE hE hp hA (cut_in hE hpre hS (mk_regions hA) (by decide) (by decide)
      (by decide) _ (more1 (by decide) (by rw [h22]; exact (entry_facts hpre hfns hi).2))) (cuts := [86, 71, 96])
      (jt := jumpTable code) wLoopN
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ hmalU hm hpc (by decide +kernel) (by decide +kernel),
      fun st' ⟨hm, hc, hpc⟩ ↦ hnext hm hpc (by decide +kernel) (by decide +kernel)
        (fun h ↦ absurd ((sub32_of hc.1).trans (decide_eq_true h)) Bool.false_ne_true),
      fun st' ⟨hm, hc, hpc⟩ ↦ hmalU hm hpc (by decide +kernel) (by decide +kernel),
      fun st' ⟨hm, hc, hpc⟩ ↦ hnext hm hpc (by decide +kernel) (by decide +kernel)
        (fun h ↦ absurd ((sub32_of hc.1).trans (decide_eq_true h)) Bool.false_ne_true),
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- an empty name: the `String` of capacity `0`
    have hP := P0.step (g := g) (g' := g) hpre hS hP0 hm hA.wf rfl rfl h0 (lim := [])
      (by decide +kernel) (by decide)
    refine hstr _ _ (step_to (B := str) hA hm hpc (σ := [(26, .lit 1), (25, .lit 0)]) (p := 4) (lim := [])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq ↦ by cases hq) rfl
      (by decide +kernel) ⟨hP.1, σ0, [], ⟨hP.2.1,
        hpre.pre.1.2.2.1.kept_rt (hA.kept.trans (hm.kept_ro hA.wf)), .refl hP.2.2.1, fun a h ↦ .inl h, hP.2.2.2⟩,
        ⟨show (BitVec.ofNat 64 0).toNat < 2 ^ 63 by decide, .inl ⟨rfl, rfl⟩⟩, fun b ↦ by simp,
        fun b hb ↦ by cases hb⟩)
  · -- a name: `malloc` of its length
    have hne : (loopN.envAt k g st.data).load 4 16 8 ≠ 0 := fun h ↦
      absurd ((cZero_spec (x := .load 4 16 8) hc.1).trans (decide_eq_true h)) Bool.false_ne_true
    exact hmal _ _ (step_to (B := mal) hA hm hpc (σ := [(24, .load 4 8 8), (25, .load 4 16 8)]) (p := 4)
      (lim := []) (by decide +kernel) (fresh2_none (by decide)) (fun q hq ↦ by cases hq) rfl
      (by decide +kernel)
      ⟨⟨P0.step (g := g) hpre hS hP0 hm hA.wf rfl rfl h0 (lim := []) (by decide +kernel)
        (by decide), hname⟩, hne⟩)
  · -- `capacity_overflow`: no name has `2^63` bytes
    have h1 := sign_neg (x := (loopN.envAt k g st.data).load 4 16 8) hc.1
    have h2 := (NameOk.facts hpre hname).1
    omega

/-- **`fn_at`'s loop without a line**: `malloc` of the name (`mal`), the empty name's `String`
(`str`); a name's length is below `2^63`, so `capacity_overflow` is not reached. By induction on the entries left. -/
theorem loopN_run (hp : Placed code k) (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S)
    (hmal : Reach Stp E rt S σ0 m0 k mal (MalP rt σ0 m0))
    (hstr : Reach Stp E rt S σ0 m0 k str (StrP rt σ0 S m0 25 26)) :
    Reach Stp E rt S σ0 m0 k loopN (LoopP rt σ0 m0) := by
  suffices h : ∀ n g st, At2 k m0 fsz (Out σ0 S m0) NoH loopN (LoopP rt σ0 m0) g st (rtRel σ0.own) →
      (g 23).toNat = 32 * n → Eventually (E.tr) (Done Stp rt S σ0 m0) st from
    fun g st hA ↦ by
      obtain ⟨-, fp, fl, i, -, -, -, h23⟩ := hA.p
      exact h _ g st hA h23
  intro n
  induction n with
  | zero =>
    intro g st hA h23
    obtain ⟨-, fp, fl, i, -, hi, -, h23'⟩ := hA.p
    exact absurd h23 (by omega)
  | succ n ih => exact loopN_succ hp hE hpre hS hmal hstr ih

end

end

end ProverX64V3Clmul.Execute.ErrNew
