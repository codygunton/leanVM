module

public import ProverX64V3Clmul.Shim.StartK.FGKit
public import ProverX64V3Clmul.Shim.StartK.FGChecks

/-!
# `start`'s phase F's end: the witness's `Vec` (`l91` to `vwOp`)

The arm sizes used up, `vec_with::<(String, Vec<Vec<F192>>)>` (the `Op` copy) of the stream records'
count: `ALLOC_FAILED`, or the witness's empty `Vec`, `start` leading to the streams' loop.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

@[expose] public section

section
variable [Host] {c : SC}

/-- **The witness's `vec_with`** at `l91`, no arm size left: `vwOp`. -/
theorem l91_vwOp (h : SHyp c) (hvw : Callees.VecWith.VwSpecAl Callees.VecWith.opSym 8 48 c.rt c.S)
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c l91 (PL91 c) g s) {s1 : MachineState}
    (hm : Match (l91.envAt c.k g s.data) wL91.S1 s1.data)
    (hc : ((SBool.cmp .eq .W64 (.bin .and .W64 (.var 43) (.var 43)) (.lit 0)).not).eval
      (l91.envAt c.k g s.data) = false)
    (hpc : Stop.Ok (l91.envAt c.k g s.data) c.k s1 (.call Callees.VecWith.opSym 426)) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ AtS c vwOp (PVwOp c) (gC σL911_vwOp [] vwM (l91.envAt c.k g s.data) s2.data) s2) s1 := by
  obtain ⟨o, names, prog, m, lists, arms, hlead, hF⟩ := hA.p
  have henv : (l91.envAt c.k g s.data).vars = g := rfl
  have h43 : g 43 = BitVec.ofNat 64 0 := (and_self_ne0 hc).mpr rfl
  have harms : arms = [] := by
    have := hF.arms.1
    rw [lo_lt (by decide), h43] at this
    exact List.eq_nil_of_length_eq_zero this.symm
  subst harms
  rw [restF_nil] at hlead
  obtain ⟨hok, hlim, hcv, hrsp0, hrdi0, hrsi0⟩ := ckL911_vwOp
  have hw : writesWithin wL91.S1 [(0, 0, 8)] = true := callOk2_ww hok
  have hrsi : reg s1.data .rsi = g 37 := hm.regs .rsi (.var 37) hrsi0
  have hb0 : (l91.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
  have := h.rsp
  have hbt := SC.base_toNat h
  refine vw_call h (by decide) hvw rfl rfl rfl hA hF.base
    (fun r _ _ h6 hr ↦ absurd (regions_lt hr) (by show ¬ r < 6; omega)) hm hpc hw hlim hrsp0 hrdi0
    rfl (resM := vwM) hok (by decide) rfl rfl hcv fun d2 new hb2 hfr hblk _ hout ↦ ?_
  have hsv : ∀ j, j ≠ 69 → j ≠ 70 → j ≠ 71 →
      gC σL911_vwOp [] vwM (l91.envAt c.k g s.data) d2 j = g j := fun j h1 h2 h3 ↦ by
    rw [gC_sv rfl (by simp [vwM, h1.symm, h2.symm, h3.symm])]
    rfl
  have hmem : ∀ j o, (0, o, j) ∈ vwM → gC σL911_vwOp [] vwM (l91.envAt c.k g s.data) d2 j =
      word d2.dmem (c.base + BitVec.ofNat 64 o) := fun j o hj ↦ by
    simp only [vwM, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hj
    rcases hj with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> rw [gC_mem rfl rfl, hb0]
  have h8 : c.base + BitVec.ofNat 64 24 + 8#64 = c.base + BitVec.ofNat 64 32 := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Model.End.Repr.addr_add]
  have h16 : c.base + BitVec.ofNat 64 24 + 16#64 = c.base + BitVec.ofNat 64 40 := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ProverAsm.Model.End.Repr.addr_add]
  have g69 := hmem 69 24 (by simp [vwM])
  have g70 : gC σL911_vwOp [] vwM (l91.envAt c.k g s.data) d2 70 =
      word d2.dmem (c.base + BitVec.ofNat 64 24 + 8#64) := by rw [h8]; exact hmem 70 32 (by simp [vwM])
  have g71 : gC σL911_vwOp [] vwM (l91.envAt c.k g s.data) d2 71 =
      word d2.dmem (c.base + BitVec.ofNat 64 24 + 16#64) := by rw [h16]; exact hmem 71 40 (by simp [vwM])
  have hlo : lo (gC σL911_vwOp [] vwM (l91.envAt c.k g s.data) d2) = lo g :=
    gC_lo rfl rfl (by decide) henv
  -- `FCore` after the call.
  have hhdr : AgreeAt s.data.dmem d2.dmem c.mapA 48 := mapA_agree fun o h48 ho hout ↦
    vw_frame_keep h rfl hA.fixed (by decide) hfr h48 ho hout
  have hstat := ctrl_agree hF.base.2.2.2.2 hb2.2.2.2.2 hF.map.2.2
  have hcore : ∀ more', SBase c (nameOpBlocks (lo g) ++ hintsBlocks s.data.dmem c.mapA ++ more') d2 →
      FCore c (lo g) d2 names prog m lists [] more' := fun more' hb' ↦
    (hF.frame0 hstat (fun b hb i hi ↦ hblk b (List.mem_append_left _ hb) i hi) hhdr hb').1
  rw [List.append_nil] at hb2
  rcases vwOut8 hout with ⟨hw0, hby, rfl, hrf⟩ | ⟨hw0, hw16, hq0, hq8, hcap, rfl⟩
  · refine ⟨o ++ [false], names, prog, m, lists, .inl ⟨by rw [g69, hw0], hby, ?_, ?_⟩⟩
    · refine ⟨hlead.trans fun r ↦ ?_, fun _ ↦ hrf ?_⟩
      swap
      · have h1 := (area_ok h (j := 5) (by decide)).1
        change c.A.streams.length < _ at h1
        have h2 : (lo g 37).toNat = _ := hF.streams.2.1
        rw [lo_lt (by decide)] at h2
        rw [hrsi, h2]
        omega
      exact Leads.bind_error (f := fun _ ↦ streamsAt names [] c.ct.streams
        c.ct.entries c.ct.values >>= restH c.hd prog m) Consumes.reserve_false r
    · rw [hlo]
      exact hcore [] (by rw [List.append_nil] at hb2; rw [List.append_nil]; exact hb2)
  · rw [hrsi] at hcap hb2 hw0
    have h37 := hsv 37 (by decide) (by decide) (by decide)
    refine ⟨o ++ [true], names, prog, m, lists, .inr ⟨by rw [g69, hw0, h37], by rw [g71, hw16],
      by rw [g70]; exact hq0, by rw [g70]; exact hq8, ?_, hlead.trans (Leads.bind Consumes.reserve_true), ?_⟩⟩
    · rw [g69, hw0]
      generalize hN : (2 : Nat) ^ 63 = N at hcap ⊢
      omega
    · rw [hlo, g69, g70, hw0]
      exact hcore _ hb2
end

end

end ProverX64V3Clmul.Shim.StartK
