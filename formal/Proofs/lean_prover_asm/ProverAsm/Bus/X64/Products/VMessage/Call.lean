module

public import ProverAsm.Bus.X64.Products.VMessage.Search.Steps
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Bus.X64.Products.SpecsW

/-!
# `vertical::message`'s task: a call from the loop

`vcall`: a leaf from a cut that carries `Bs` (its regions from the realignment on, the local area
and the return slot born), calling a function with RSP at the return slot whose contract writes the
local area's `[o, o + n)` and its own stack below the return slot. The cut after the call holds given
what the callee's contract says, memory as at the entry outside `Wr`, the direction flag clear.
`slot_stack`: the callee's stack, from the return slot.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees

set_option Elab.async false

public section

section
variable [Host] {rt : Runtime} {S : Nat} {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq}
  {task : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S [(reg m0 .rdi, 96)] m0)]

/-- **The callee's stack** from the return slot (RSP 8 below the local area): `Sc` bytes below it
mapped, within the task's stack, below the return slot. -/
theorem slot_stack (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S) {Sc : Nat}
    (hSc : Sc + 5816 ≤ S) {g : Nat → BitVec 64} {d d' : MachineData} (hB : Bs S m0 g d)
    (hk : Kept m0.dmem d'.dmem) (hrsp : rspOf d' = g 21 - 8#64) :
    StackOk d' Sc ∧ (rspOf d').toNat = locTop m0 - 5704 ∧
      ∀ a, scratch d' Sc a → (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < locTop m0 - 5704 := by
  have hlt := locTop_le hpre hS
  have hst := TaskPre.stack hpre.1
  have t21 := hB.loc
  have r1 : (rspOf d').toNat = locTop m0 - 5704 := by
    rw [hrsp, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), t21]
    omega
  have e : (rspOf d' - BitVec.ofNat 64 Sc).toNat = locTop m0 - 5704 - Sc := by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), r1]
  refine ⟨⟨by omega, by omega, (TaskPre.stack_part hpre.1 (by omega) hk (by rw [e]; omega)
    (by rw [e]; omega)).1⟩, r1, fun a ha => ?_⟩
  unfold scratch at ha
  rw [inRange_iff (by rw [e]; omega), e] at ha
  omega

/-- **The calling rule and the library's fixed bytes at a call of `memcpy`** from the return slot, its destination in the
task's stack. -/
theorem slot_data (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S) {Sc : Nat}
    (hSc : Sc + 5816 ≤ S) {g : Nat → BitVec 64} {d d' : MachineData} (hB : Bs S m0 g d) (hdf : d'.df = false)
    (hmem : SameOutside m0.dmem d'.dmem (Wr S m0)) (hrsp : rspOf d' = g 21 - 8#64)
    (hd : ∀ a, InRange (reg d' .rdi) (reg d' .rdx).toNat a → scratch m0 S a) : DataRule rt (CopyMem Sc d') d' := by
  have hlt := locTop_le hpre hS
  have hst := TaskPre.stack hpre.1
  have t21 := hB.loc
  have h64 : locTop m0 % 64 = 0 := by unfold locTop; omega
  have r1 : (rspOf d').toNat = locTop m0 - 5704 := by
    rw [hrsp, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), t21]
    omega
  have e : (rspOf d' - BitVec.ofNat 64 Sc).toNat = locTop m0 - 5704 - Sc := by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), r1]
  have hsr : ∀ a, scratch m0 S a → scratchRet m0 S a := fun a h => by
    unfold scratchRet; unfold scratch at h; unfold InRange at h ⊢; omega
  refine hpre.2.2.2.2.2.2.2.sub (.of (by rw [r1]; omega) hdf) (hmem.mono fun a h => h.imp_left (hsr a)) fun a h => .inl (hsr a ?_)
  rcases h with h | h
  · exact hd a h
  · rw [scratch_iff hpre]
    unfold scratchRet at h
    rw [inRange_iff (by rw [e]; omega), e] at h
    omega

/-- **A call from a cut that carries `Bs`**: the callee writes the local area's `[o, o + n)` and its
own stack; at `B`, given its contract, `Bs`'s memory and flag. -/
theorem vcall (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S) {Sc : Nat}
    (hSc : Sc + 5816 ≤ S) {l : Label} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    {Wc : MachineData → BitVec 64 → Prop} (hspec : SpecW C (Kraken.Labels.label! l) Pc Qc Wc)
    {A B : Cut2} (hAr : A.rs.take 8 = baseRs) (hAb : A.born = [6, 7])
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    {Sy : SState} (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) A P g st)
    (hP : P g st.data → Bs S m0 g st.data) (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i)) (hrsp : rspOf st1.data = g 21 - 8#64)
    {o n : Nat} (hon : o + n ≤ 5696)
    (hWc : ∀ q, Wc st1.data q → InRange (g 21 + BitVec.ofNat 64 o) n q ∨ scratchRet st1.data Sc q)
    (hPc : StackOk st1.data Sc → st1.data.df = false → SameOutside m0.dmem st1.data.dmem (Wr S m0) → Pc st1.data)
    (hQc : ∀ m', Qc st1.data m' → SameOutside st1.data.dmem m'.dmem
        (fun a => InRange (g 21 + BitVec.ofNat 64 o) n a ∨ scratch st1.data Sc a) ∧
      Kept st1.data.dmem m'.dmem ∧ (∀ r, calleeSaved r = true → m'.regs.get64 r = st1.data.regs.get64 r) ∧
      m'.df = false)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    (hok : callOk2 σ res resM A B p Sy dirtyB [(6, o, o + n)] [] = true)
    (hcv : (A.dirty ++ dirtyB ++ [(6, o, o + n)]).all (covered σ (exOf res resM) A B) = true)
    (hnext : ∀ st2 : MachineState, Qc st1.data st2.data →
      SameOutside m0.dmem st2.data.dmem (Wr S m0) → st2.data.df = false →
      SameOutside st1.data.dmem st2.data.dmem
        (fun a => InRange (g 21 + BitVec.ofNat 64 o) n a ∨ scratch st1.data Sc a) →
      Fresh2 m0 st2.data (Closure.Out S m0) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually C.tr (fun st2 => At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) B P'
      (gC σ res resM (A.envAt k g st.data) st2.data) st2) st1 := by
  have hB := hP hA.p
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hlt := locTop_le hpre hS
  have hst := TaskPre.stack hpre.1
  have t21 := hB.loc
  have t22 := g22_toNat hpre hS hB
  obtain ⟨hstk, -, hsc⟩ := slot_stack hpre hS hSc hB hk0 hrsp
  have hw : writesWithin Sy dirtyB = true := by
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  have hdf1 : st1.data.df = false := hm.df.trans hB.df
  have hmem1 : SameOutside m0.dmem st1.data.dmem (Wr S m0) :=
    hB.mem.trans (hm.sameOutside_within hA.wf hw) |>.mono fun a h =>
      h.elim id fun h => lim_wr hpre hS hAr hB hA.fixed (by decide) h
  have h6 : (A.regions g)[6]? = some (g 21, 5696) := by
    rw [Cut.regions_get, show A.rs[6]? = baseRs[6]? by
      rw [← hAr, List.getElem?_take, ite_eq_left_iff.mpr (fun h => absurd (by decide : 6 < 8) h)]]
    rfl
  have h7 : (A.regions g)[7]? = some (g 22, 8) := by
    rw [Cut.regions_get, show A.rs[7]? = baseRs[7]? by
      rw [← hAr, List.getElem?_take, ite_eq_left_iff.mpr (fun h => absurd (by decide : 7 < 8) h)]]
    rfl
  have eo : (g 21 + BitVec.ofNat 64 o).toNat = (g 21).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hin : ∀ {a : BitVec 64}, InRange (g 21 + BitVec.ofNat 64 o) n a →
      (g 21).toNat + o ≤ a.toNat ∧ a.toNat < (g 21).toNat + o + n := fun h => by
    rw [inRange_iff (by rw [eo]; omega), eo] at h
    exact h
  have hWr : ∀ q, Wc st1.data q → C.Wr q := fun q hq => by
    have h1 := hpre.1.2.1.1
    have hr : (rspOf st1.data).toNat = (g 21).toNat - 8 := by
      rw [hrsp, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
    have hl : locTop m0 = ((rspOf m0).toNat - 48) / 64 * 64 := rfl
    rcases hWc q hq with h | h
    · exact wIn_rng (S := S) (outs := [(reg m0 .rdi, 96)]) hpre.1.2.1 (by rw [eo]; omega) (by rw [eo]; omega) h
    · exact wIn_below (S := S) (outs := [(reg m0 .rdi, 96)]) hpre.1.2.1 (by rw [hr]; omega) (by rw [hr]; omega) h
  refine At2.callR (tr := C.tr) hA hm hpc (SpecW.specR hspec) ⟨hPc hstk hdf1 hmem1, hWr⟩ rfl (lim := dirtyB) (clim := [(6, o, o + n)]) (cp := [])
    (Rc := scratch st1.data Sc) hok fun st2 hq => ?_
  obtain ⟨hso, hkept, hsaved, hdf2⟩ := hQc _ hq
  have hmem2 : SameOutside m0.dmem st2.data.dmem (Wr S m0) :=
    hmem1.trans hso |>.mono fun a h => h.elim id fun h => .inl ((scratch_iff hpre).mpr
      (h.elim (fun h => by have := hin h; omega) (fun h => by have := hsc a h; omega)))
  obtain ⟨hfr, hal, hbd, hP'⟩ := hnext st2 hq hmem2 hdf2 hso
  refine ⟨⟨fun a ha => hso a fun h => ha (h.elim (fun h => .inl ⟨(6, o, o + n), List.mem_singleton_self _,
      g 21, 5696, h6, by have := hin h; dsimp only; omega, by have := hin h; dsimp only; omega⟩) (fun h => .inr (.inl h))),
    fun a h => .inl ((TaskPre.Out_iff hpre.1 (by omega)).mpr (by have := hsc a h; omega)),
    fun r' b n' hr j hj h => ?_, hkept, hsaved⟩, (fun c hc => by cases hc), hfr, hal, hbd,
    fun a h => h.elim (fun h => .inl (covered_all (gC_gok _ _ _ _ _) hcv h)) (fun h => h.elim), hP'⟩
  have hs := hsc _ h
  change (A.regions g)[r']? = some (b, n') at hr
  by_cases hb : r' ∈ A.born
  · rw [hAb] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · rw [h6] at hr; cases hr
      rw [toNat_add_ofNat _ _ (by omega)] at hs; omega
    · rw [h7] at hr; cases hr
      rw [toNat_add_ofNat _ _ (by omega)] at hs; omega
  · exact hA.outer r' b n' hr hb j hj ((TaskPre.Out_iff hpre.1 (by omega)).mpr (by omega))

end

end

end ProverAsm.Bus.X64.Products.VMessage
