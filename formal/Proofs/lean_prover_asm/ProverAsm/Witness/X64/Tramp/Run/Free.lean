module

public import ProverAsm.Witness.X64.Tramp.Run.Slice
public meta import ProverAsm.Witness.X64.Tramp.Run.Walks

/-!
# `run`'s trampoline: a block task's frees

`c26_step`: with the task's block of the column done, `free` of `u` reaches `c32`; `c32_step`:
`free` of the state reaches the task's end (`c34`), the claim holding no block.
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- A block task's facts with its block of the column done, but the blocks. -/
def PD0 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ TaskG x g ∧ BlockG x g ∧ ColDone x x.start ((g 25).toNat + 1) d.dmem ∧
    d.df = false ∧ g 32 ≠ 0 ∧ g 38 ≠ 0

/-- At the frees (`c26`): the block of the column done, the state and `u` held. -/
def P26 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := PD0 x g d ∧ Held x (blks g) d.dmem

/-- After the first free (`c32`): the state held. -/
def P32 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PD0 x g d ∧ Held x [(g 32, blockBytes)] d.dmem

section
variable [Host] {k : Nat} {x : Ctx} {tb : BitVec 64}

/-- **The first free**: `free` of `u`. -/
theorem c26_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) c26 (P26 x) g st (rtRel x.Oth)) :
    Eventually (x.tr (blks g)) (AtCall x tb (blks g) (fun bs' st2 ↦
      ∃ g', At2 k x.m0 48 x.Out (Hh x) c32 (P32 x) g' st2 (rtRel x.Oth) ∧ g' 25 = g 25 ∧ bs' = [(g' 32,
          blockBytes)]) st) st := by
  obtain ⟨⟨hB, ht, hbg, hcol, hdf, h32, h38⟩, hheld⟩ := hA.p
  have hB' := hB
  obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hB
  refine At2.walkR allocRun hp hA (cut_in hx hA rfl rfl (by decide) f20 (blks g)) (cuts := cuts)
      (jt := jumpTable code) w26 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c26.envAt k g st.data
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 1320)]) chk_26.1
  have hWs : ∀ a, InLim env [(4, 0, 1320)] a → scratchRet x.m0 x.S a := fun a h ↦ hx.limFrame rfl f20 h
  have hk1 : KeptOff x.Oth x.m0.dmem st1.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
  have hr : rspOf st1.data = x.fr - 8#64 := (rsp_call rfl hm chk_26.2.1).trans f20
  have hcol1 := hcol.frame ht.2.1 hW fun a h hin ↦ (hx.mineOff hin).1 (hWs a h)
  have hrdi : reg st1.data .rdi = g 38 := hm.regs .rdi (.var 38) chk_26.2.2.1
  have he : List.erase (blks g) (g 38, blockBytes) = [(g 32, blockBytes)] := List.erase_cons_head ..
  refine .done _ ⟨⟨hW.mono fun a h ↦ .inr (.inl (hWs a h)), hm.kept_ro hA.wf⟩,
    .free (hx.heapCall hr hk1 (hm.df.trans hdf)) hpc.1 (b := (g 38, blockBytes)) List.mem_cons_self hrdi fun st2 hq ↦
      ⟨gC [] [] [] env st2.data, ?_, rfl, he⟩⟩
  rw [he] at hq
  refine At2.call_result (B := c32) (σ := []) (res := []) (resM := []) (p := 9) (lim := [(4, 0, 1320)])
    (clim := []) (cp := []) (Qc := fun _ d ↦ d = st2.data)
    (Rc := fun q ↦ scratch st1.data x.S' q ∨ ¬ AllocRd x.S x.R x.W x.m0 [(g 32, blockBytes)] q)
    hA hm rfl chk_26.2.2.2 (hq.pc.trans hpc.2) hq.rsp rfl fun st3 h3 ↦ ?_
  rw [h3]
  have hcol2 := ColDone.back hx ht.2.1 hcol1 hr hq
  exact ⟨hx.backEff hA rfl hr hq, (fun c hc ↦ by cases hc), fresh2_none (by decide),
    baseAliases_ok rfl rfl (by show g 26 = g 21; rw [f26, f21]), frameAlign_ok hx rfl rfl f20,
    fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) (by decide +kernel)
      (H' := Hh x (gC [] [] [] env st2.data)) (fun a h ↦ h) a h).elim .inl
        fun h ↦ .inr (.inl h), ⟨hB', ht, hbg, hcol2, hq.df, h32, h38⟩, (hheld.frame (hm.kept_ro hA.wf)).tail.back hq⟩

/-- **The second free**: `free` of the state. -/
theorem c32_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) c32 (P32 x) g st (rtRel x.Oth)) :
    Eventually (x.tr [(g 32, blockBytes)]) (AtCall x tb [(g 32, blockBytes)] (fun bs' st2 ↦
      ∃ g', At2 k x.m0 48 x.Out (H34 x) c34 (P34 x) g' st2 (rtRel x.Oth) ∧ g' 25 = g 25 ∧ bs' = []) st) st := by
  obtain ⟨⟨hB, ht, hbg, hcol, hdf, h32, h38⟩, hheld⟩ := hA.p
  have hB' := hB
  obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hB
  refine At2.walkR allocRun hp hA (cut_in hx hA rfl rfl (by decide) f20 [(g 32, blockBytes)]) (cuts := cuts)
      (jt := jumpTable code) w32 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c32.envAt k g st.data
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 1320)]) chk_32.1
  have hWs : ∀ a, InLim env [(4, 0, 1320)] a → scratchRet x.m0 x.S a := fun a h ↦ hx.limFrame rfl f20 h
  have hk1 : KeptOff x.Oth x.m0.dmem st1.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
  have hr : rspOf st1.data = x.fr - 8#64 := (rsp_call rfl hm chk_32.2.1).trans f20
  have hcol1 := hcol.frame ht.2.1 hW fun a h hin ↦ (hx.mineOff hin).1 (hWs a h)
  have hrdi : reg st1.data .rdi = g 32 := hm.regs .rdi (.var 32) chk_32.2.2.1
  have he : List.erase [(g 32, blockBytes)] (g 32, blockBytes) = [] := List.erase_cons_head ..
  refine .done _ ⟨⟨hW.mono fun a h ↦ .inr (.inl (hWs a h)), hm.kept_ro hA.wf⟩,
    .free (hx.heapCall hr hk1 (hm.df.trans hdf)) hpc.1 (b := (g 32, blockBytes)) List.mem_cons_self hrdi fun st2 hq ↦
      ⟨gC [] [] [] env st2.data, ?_, rfl, he⟩⟩
  rw [he] at hq
  refine At2.call_result (B := c34) (σ := []) (res := []) (resM := []) (p := 9) (lim := [(4, 0, 1320)])
    (clim := []) (cp := []) (Qc := fun _ d ↦ d = st2.data)
    (Rc := fun q ↦ scratch st1.data x.S' q ∨ ¬ AllocRd x.S x.R x.W x.m0 [] q)
    hA hm rfl chk_32.2.2.2 (hq.pc.trans hpc.2) hq.rsp rfl fun st3 h3 ↦ ?_
  rw [h3]
  have hcol2 := ColDone.back hx ht.2.1 hcol1 hr hq
  exact ⟨hx.backEff hA rfl hr hq, (fun c hc ↦ by cases hc), fresh2_none (by decide),
    baseAliases_ok rfl rfl (by show g 26 = g 21; rw [f26, f21]), frameAlign_ok hx rfl rfl f20,
    fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) (by decide +kernel)
      (H' := H34 x (gC [] [] [] env st2.data)) (fun a h ↦ by
        obtain ⟨t, a1, a2, a3⟩ := h; exact ⟨t, a1, show t < (g 25).toNat + 1 by omega, a3⟩) a h).elim .inl
        fun h ↦ .inr (.inl h), hB', ht, hcol2, hq.df⟩

end

end

end ProverAsm.Witness.X64.Tramp.Run
