module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Place.Cells
public import ProverX64V3Clmul.Execute.WalkMem.E5.Place.Free
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the placed write's cells collected

At `6085` (`CollectAt`), `j` cells collected into the block `cb`:

- `collect_err`: a cell past `MAX_CELLS`, the residual `next`'s error: the error's words staged,
  `free(cb)` (`On.free_leaf`), the error to the result (`wE2`, `On.err_exit_scr`), the error exit
  (`ErrOut`).
- `collect_go`: all `n` cells: the capacity's test (its overflow dead), on to `malloc(16 n)`'s call
  (6102, `MalAt`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Place

open ProverX64V3Clmul.Runtime (FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (hasC isStop ev_at)
open ProverX64V3Clmul.Execute.WalkMem.E3 (slot_load slot_above)
open ProverX64V3Clmul.Execute.WalkMem.E5.Out (walkOk_spec)
open ProverX64V3Clmul.Execute.SegWalk (NewErrAt)
open ProverX64V3Clmul.Execute.SegRun (ErrAt walkResBytes)
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {L : Nat}

/-- **At the error exit** (7658) after an op entered at `m0` from `s0`: the fixed slots kept, the
loop at some `s'`, a step from the entry handing out the error's blocks `eb`, none the loop's, and
the error (its fault's tag `ft`, its pc the pass's) at the result. -/
def ErrOut (c : Ctx) (k : Nat) (s0 : LS) (L : Nat) (m0 : MachineData) (ft : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 7658) ∧ KeepsSlots c m0 st.data ∧ ∃ (s' : LS) (eb : List Region),
    On c s' L st.data ∧ Step c s0 s' eb m0 st.data ∧ ErrFor c st.data.dmem eb ft ∧
    ∀ b ∈ eb, b ∉ s'.blocks

/-! ## A runtime function's GOT slot as a walk's region -/

/-- The environment with a runtime function `l`'s GOT slot as region `5` (read-only) is well
formed. -/
theorem got_wf {s : LS} {m : MachineData} (hon : On c s L m) {l : Label} (hl : l ∈ runtimeSyms)
    (ret : BitVec 64) : (c.env m [(gotAddr l, 8)] [5] ret).WFRo := by
  obtain ⟨hgw, hgnw, -⟩ := hon.rt.2.2.2.2.1.1 l hl
  exact hon.env_wf
    (fun e he ↦ by simp only [List.mem_singleton] at he; subst he; exact ⟨hgw.1, hgnw⟩)
    (fun e he r hr ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact (Hints.apart_of_notIn (c.fixedRegs_pos r hr) (by decide) (hon.fixed_noWrap hr)
        (hon.held.got r (List.mem_append_left _ hr) l hl)).symm)
    (fun j j' e e' hj _ he he' ↦ by
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at he he' hj)

/-- The GOT slot's bytes: the label's address. -/
theorem got_bytes {s : LS} {m : MachineData} (hon : On c s L m) {l : Label} (hl : l ∈ runtimeSyms)
    {ro : List Nat} {ret : BitVec 64} :
    ∀ i < 8, m.dmem.get? ((c.env m [(gotAddr l, 8)] ro ret).base 5 + BitVec.ofNat 64 (0 + i)) =
      some (Sym.byteOf ((Sym.label l).eval (c.env m [(gotAddr l, 8)] ro ret)) i) := by
  obtain ⟨hgw, -, -⟩ := hon.rt.2.2.2.2.1.1 l hl
  intro i hi
  rw [E1.env_base5, Nat.zero_add]
  show _ = some (Sym.byteOf (Kraken.Labels.label! l).toBitVec i)
  rw [Hints.get?_of_wordAt hgw hi, Hints.byteOf_eq']

/-! ## A cell past `MAX_CELLS`: the error -/

/-- A frame byte of `m` at region `0`'s offset `o`, as a byte of a load of it. -/
theorem frame_byte {s : LS} {m : MachineData} (hon : On c s L m) {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} {off n t o : Nat} (ht : t < n) (hn : n ≤ 8) (he : off + t = o)
    (ho : o < frameBytes) :
    m.dmem.get? (c.R - 8#64 + BitVec.ofNat 64 o) =
      some (Sym.byteOf ((c.env m ex ro ret).load 0 off n) t) := by
  rw [Sym.byteOf_load ht hn, he, E1.env_base0]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
    (hon.held.frame_mapped (Hints.inRange_off0 (b := c.R - 8#64) (n := frameBytes) ho)).1
  exact hx.trans (by rw [show (c.env m ex ro ret).mem0 = m.dmem from rfl, hx]; rfl)

/-- **A cell past `MAX_CELLS`** (6085, `CollectAt`'s error, `next`'s `OutOfMemory` at the residual
`464(%rsp)`): `free` of the cells' block, the error to the result, the error exit; or a stop. -/
theorem collect_err (hpl : Placed ExecuteMem.code k) (hfree : FreeSpec c.rt c.S) {s0 : LS}
    {m0 : MachineData} (h0 : On c s0 L m0) {md : MachineData} {sP : LS} {base n pc j : Nat}
    {cb : BitVec 64} {s : LS} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 6085))
    (hC : CollectAt c s0 L m0 md sP base n pc j cb s st.data) (hjn : j < n) {ee : List Region}
    {f : Nat → Option UInt8} (hst : Step c s0 s ([(cb, 16)] ++ ee) m0 st.data)
    (hfresh : ∀ b ∈ ee, b ∉ s.blocks) (hcb : (cb, 16) ∉ ee)
    (hnew : NewErrAt st.data.dmem (c.slot 464) f pc ee)
    (htag : WordAt st.data.dmem (c.slot 464 + 24#64) 4 6) (hpcI : c.PcIs pc) :
    Eventually (step1 Host.exe) (fun st' ↦ ErrOut c k s0 L m0 6 st' ∨ FailStop c.Wide st') st := by
  have hon := hC.on
  have hnw := hon.frame_noWrap
  have hF : frameBytes = 2696 := rfl
  have hfS : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have hj4 : j < 4 := by have := hC.le; omega
  set ret := (Host.addrOf (k + 8048)).toBitVec with hret
  set env := c.env st.data [(gotAddr "free", 8)] [5] ret with henv
  have hwf : env.WFRo := got_wf hon hfS ret
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hm : Match env (sColl j) st.data := by
    refine hon.handler_match (fun l hl ↦ ?_) (by simp) (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (by simp)
    · simp only [List.mem_singleton] at hl; subst hl; exact E1.env_base5
    · simp only [List.mem_singleton] at hp; subst hp; exact hC.r13
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact got_bytes hon hfS i hi
      · show st.data.dmem.get? (env.base 0 + BitVec.ofNat 64 (1328 + i)) = _
        rw [E1.env_base0]
        exact slot_byte hC.w1320 (x := BitVec.ofNat 64 4) rfl hi
  obtain ⟨lv, hw, hok⟩ := walkOk_spec (collect_ok j hj4 hC.le.1)
  have hokL : ∀ lf ∈ lv, collectOk j lf = true := fun lf hlf ↦ List.all_eq_true.mp hok lf hlf
  refine walk_cases hpl hw hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st1 ⟨hm1, hcs, hpc1⟩ ↦ ?_
  · have h := hokL lf hlf
    simp only [collectOk, Bool.or_eq_true, Bool.and_eq_true, isStop, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ |
      ⟨⟨⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩
    · rw [h1]; rfl
    · rw [h1]; trivial
  have h := hokL lf hlf
  simp only [collectOk, resOk, Bool.or_eq_true, Bool.and_eq_true, isStop, hasC, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, -⟩, hww⟩, hcp⟩, hrsp⟩, hrdi⟩, hrbx⟩, hr14⟩, hr15⟩, hr12⟩ |
    ⟨⟨⟨⟨⟨⟨-, hres⟩, -⟩, -⟩, -⟩, -⟩, -⟩
  swap
  · -- The residual `Ok`: refuted by the error at `464(%rsp)`.
    exfalso
    have hf := E2.okAt_of_err (ex := [(gotAddr "free", 8)]) (ro := [5]) (ret := ret) hnew
    rcases hres with hc | hc
    · have := (E2.cond_of hcs hc).symm.trans hf; exact absurd this (by decide)
    · have := E2.cond_of hcs hc
      simp only [nicheAt, SBool.eval] at this
      rw [hf] at this; exact absurd this (by decide)
  -- `free(cb)`.
  rw [hs1] at hpc1
  have hrdi' : reg st1.data .rdi = cb := by
    refine (hm1.regs .rdi _ hrdi).trans ?_
    rw [show (Sym.load 0 1336 8).eval env = _ from slot_load (o := 1328) hC.w1328,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have herase : ([(cb, 16)] ++ ee).erase (cb, 16) = ee := List.erase_cons_head _ _
  have hl0 : ∀ q ∈ [((0 : Nat), (0 : Nat), (8 : Nat)), (0, 1032, 1104)],
      q.1 = 0 ∧ q.2.2 ≤ frameBytes := by decide
  refine On.free_leaf hfree h0 hon hst hwf hm1 hrsp hww (by decide) hl0 hpc1 (b := (cb, 16)) (List.mem_cons_self) hC.temp hC.nowrap (by rw [herase]; exact hcb) hrdi'
    fun st2 σ' hpc2 hon2 hst2 kl2 hsv hfr hfr' _ _ ↦ ?_
  rw [herase] at hst2
  -- `8048`: the staged error to the result.
  obtain ⟨S3, hw3, hS3⟩ := e2_ok
  set env3 := c.env st2.data [] [] 0 with henv3
  have hb03 : env3.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb13 : env3.regions[1]? = some (c.res, walkResBytes) := rfl
  have hwf3 : env3.WFRo := hon2.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm3 : Match env3 E4.Deref.sNone st2.data := hon2.handler_match
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil)
  refine walk_then hpl hw3 hwf3 ⟨trivial, trivial⟩ hpc2 hm3
    ⟨fun st3 ⟨hm3', _, hpc3⟩ ↦ .done _ (.inl ?_), trivial⟩
  simp only [errOutOk, Row.wordAtR, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    beq_iff_eq] at hS3
  obtain ⟨⟨⟨⟨⟨⟨w0, w8⟩, w16⟩, w24⟩, hcp3⟩, hww3⟩, hrsp3⟩ := hS3
  -- The result's bytes: the error's at `464(%rsp)` in `st`.
  have hbyte : ∀ {r : Reg64} {d : Nat}, d + 8 ≤ 32 →
      (∀ t < 8, findWrite 1 (d + t) S3.mem = some (.reg r, t)) →
      lf.S.reg r = some (.load 0 (472 + d) 8) → calleeSaved r = true →
      ∀ t < 8, st3.data.dmem.get? (c.res + BitVec.ofNat 64 (d + t)) =
        st.data.dmem.get? (c.slot 464 + BitVec.ofNat 64 (d + t)) := by
    intro r d hd hwr hreg hcs' t ht
    rw [Match.reg_bytes hm3' hb13 (by have : walkResBytes = 104 := rfl; omega) hwr t ht, c.slot_add,
      show 464 + 8 + (d + t) = 472 + d + t by omega,
      frame_byte hon (ex := [(gotAddr "free", 8)]) (ro := [5]) (ret := ret) ht (le_refl 8) rfl
        (by omega)]
    show some (Sym.byteOf (reg st2.data r) t) = _
    rw [hsv r hcs', show reg st1.data r = _ from hm1.regs r _ hreg]
    rfl
  have hmap : ∀ i < 72, (env3.mem0.get? (env3.base 0 + BitVec.ofNat 64 (1032 + i))).isSome :=
    fun i hi ↦ by
      rw [Env.base_eq hb03]
      exact (hon2.held.frame_mapped (Hints.inRange_off0 (b := c.R - 8#64) (n := frameBytes)
        (by omega))).1
  have hmap1 : ∀ i < 72, (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (504 + i))).isSome :=
    fun i hi ↦ by
      rw [Env.base_eq hb0]
      exact (hon.held.frame_mapped (Hints.inRange_off0 (b := c.R - 8#64) (n := frameBytes)
        (by omega))).1
  have hres3 : ∀ i < 104, st3.data.dmem.get? (c.res + BitVec.ofNat 64 i) =
      st.data.dmem.get? (c.slot 464 + BitVec.ofNat 64 i) := by
    intro i hi
    rcases Nat.lt_or_ge i 32 with h32 | h32
    · have hq : i = 8 * (i / 8) + i % 8 := by omega
      have hr8 := Nat.mod_lt i (show 0 < 8 by decide)
      rw [hq]
      rcases (show i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 by omega) with h | h | h | h <;>
        rw [h]
      · exact hbyte (r := .rbx) (d := 0) (by decide) w0 hrbx rfl _ hr8
      · exact hbyte (r := .r14) (d := 8) (by decide) w8 hr14 rfl _ hr8
      · exact hbyte (r := .r15) (d := 16) (by decide) w16 hr15 rfl _ hr8
      · exact hbyte (r := .r12) (d := 24) (by decide) w24 hr12 rfl _ hr8
    · have e1 := Match.copy_bytes' hm3' hcp3 hb13 (by decide) hmap (i - 32) (by omega)
      rw [show 32 + (i - 32) = i by omega] at e1
      rw [e1, Env.base_eq hb03]
      -- The free kept the frame above `R`; the leaf copied `504` on to `1032`.
      have hab : InRange c.R walkFrame (c.R - 8#64 + BitVec.ofNat 64 (1032 + (i - 32))) := by
        have := slot_above (o := 1024) (n := 72) hnw (by omega) (by decide)
          (p := c.slot 1024 + BitVec.ofNat 64 (i - 32))
          (Hints.inRange_off0 (b := c.slot 1024) (n := 72) (by omega))
        rwa [c.slot_add, show 1024 + 8 + (i - 32) = 1032 + (i - 32) by omega] at this
      show st2.data.dmem.get? _ = _
      rw [hfr _ hab]
      have e2 := Match.copy_bytes' hm1 hcp hb0 (by omega) hmap1 (i - 32) (by omega)
      rw [Env.base_eq hb0] at e2
      rw [e2, c.slot_add, show 464 + 8 + i = 504 + (i - 32) by omega]
      rfl
  obtain ⟨hon3, kl3, hlift, herr⟩ := On.err_exit_scr hon2 hm3' hrsp3 (lim := [])
    (by simpa using hww3) rfl hnew htag (by decide) hpcI hres3
  exact ⟨hpc3, fun p hp ↦ (kl3 p (.inl hp)).trans ((kl2 p (.inl hp)).trans (hC.keeps p hp)),
    _, ee, hon3, hlift hst2, herr, hfresh⟩

end

#guard_axioms collect_err

end ProverX64V3Clmul.Execute.WalkMem.E5.Place
