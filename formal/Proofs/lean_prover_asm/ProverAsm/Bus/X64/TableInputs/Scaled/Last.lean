module

public import ProverAsm.Bus.X64.TableInputs.Scaled.Load

/-!
# `BusForm::scaled`: the constant and the return

`z2_step`: no product, the address `8`. `fin_step`: the constant's product. `rqf_step`: the form stored, the return.
-/

namespace ProverAsm.Bus.X64.TableInputs.Scaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.TableInputs ProverAsm.Bus.X64.Sret
open ProverAsm.Model.Bus.Balance (BusForm)
open ProverX64V3Clmul.Bus.BusFormScaled (code)

set_option Elab.async false

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f : BusForm} {w : E} {cp pp : BitVec 64}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **No product.** -/
theorem z2_step (hp : Placed code k) (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0)
    (hA : AtS k rt S fsz 72 σ0 m0 z2 (bl1 f) (PK f w true) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtS k rt S fsz 72 σ0 m0 fin (bl2 f) (PF f w) g' st') st := by
  have hb := bases hA rfl rfl
  obtain ⟨σ, H, -, hV, h22, hz⟩ := id hA.p
  have h0 := hz.mpr rfl
  have lw := w_load (env := z2.envAt k g st.data) C I H rfl hb.g3
  have e : psOf f w = [] := List.eq_nil_of_length_eq_zero (by rw [psOf_length, h0])
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZ2 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  refine .done _ ⟨_, AtS.edge C hA hm hpc okZ cks.2.2.2.2.2.2.2.2.2.2.2.1 (by
    rw [bl2, h0]; rfl)
    fun _ _ _ _ _ ↦ ⟨regs_flat C ⟨hb.g4, hb.g3, hb.g18, hb.g19⟩ rfl rfl rfl, (fun _ hq ↦ nomatch hq),
      tab_bound hb.g19 I.al, ⟨hV.congr fun a _ ↦ same_nil hA hm (ww_edge okZ) a, h22, ⟨?_, ?_⟩, ?_, fun _ ↦ rfl⟩,
      ⟨lw 0, lw 1, lw 2⟩⟩⟩
  · show BitVec.ofNat 64 8 ≠ 0
    decide
  · show (BitVec.ofNat 64 8).toNat % 8 = 0
    decide
  · rw [e]
    exact ⟨by unfold NoWrap; have := (gOf σZ (z2.envAt k g st.data) 26).isLt; simp; omega,
      fun i hi ↦ by simp at hi⟩

/-- **The constant's product.** -/
theorem fin_step (hp : Placed code k) (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0)
    (hA : AtS k rt S fsz 72 σ0 m0 fin (bl2 f) (PF f w) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtS k rt S fsz 72 σ0 m0 rqf (bl2 f) (PR f w) g' st') st := by
  have hb := bases hA rfl rfl
  obtain ⟨σ, H, -, hV, hw⟩ := id hA.p
  obtain ⟨-, -, -, -, lc⟩ := form_load (env := fin.envAt k g st.data) C I H rfl hb.g4
  have hred := nets_red netF (env := fin.envAt k g st.data) hw lc
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wFin ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  exact .done _ ⟨_, AtS.edge C hA hm hpc okF cks.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl fun _ _ _ _ _ ↦
    ⟨regs_flat C ⟨hb.g4, hb.g3, hb.g18, hb.g19⟩ rfl rfl rfl, (fun _ hq ↦ nomatch hq), tab_bound hb.g19 I.al,
      hV.congr fun a _ ↦ same_nil hA hm (ww_edge okF) a, hred⟩⟩

omit [Host] in
theorem usize_ofNat {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a (BitVec.ofNat 64 n).toNat)
    (hn : n < 2 ^ 64) : UsizeAt d a n := by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h

/-- **The form stored**, and the return. -/
theorem rqf_step (hp : Placed code k) (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0)
    (hA : AtS k rt S fsz 72 σ0 m0 rqf (bl2 f) (PR f w) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      ScaledPost rt S σ0 f w m0 st'.data) st := by
  have hn := I.nl
  have hk := I.kl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRqf ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨e1, e2, σ, H, H', ⟨hV, hred⟩, hpost, hng⟩ := hA.exit C hm hpc okR cks.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hV' := hV.congr fun a ha ↦ hA.kept_blk C cks.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ww_exit okR) hm H ha
    fun r hr ↦ nomatch hr
  obtain ⟨⟨h20, h25, hes⟩, h22, h26, hps, h8⟩ := hV'
  have hb1 : (rqf.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 72) := by
    show some (g 5, 72) = _
    rw [hA.base1]
  have hw : ∀ {j : Nat} {v : Sym}, [Sym.var 20, .var 25, .var 20, .var 22, .var 26, .var 22][j]? = some v → j < 6 →
      UsizeAt st'.data.dmem (off (reg m0 .rdi) (8 * j)) (v.eval (rqf.envAt k g st.data)).toNat := fun {j v} h hj ↦ by
    have := word_leaf hm hb1 stR.1 (j := j) h (by omega)
    rwa [Nat.zero_add] at this
  have u0 : UsizeAt st'.data.dmem (off (reg m0 .rdi) 0) f.coeffs.size :=
    usize_ofNat (h20 ▸ hw (j := 0) rfl (by decide)) (by omega)
  have u1 : UsizeAt st'.data.dmem (off (reg m0 .rdi) 8) (g 25).toNat := hw (j := 1) rfl (by decide)
  have u2 : UsizeAt st'.data.dmem (off (reg m0 .rdi) 16) f.coeffs.size :=
    usize_ofNat (h20 ▸ hw (j := 2) rfl (by decide)) (by omega)
  have u3 : UsizeAt st'.data.dmem (off (reg m0 .rdi) 24) f.prods.length :=
    usize_ofNat (h22 ▸ hw (j := 3) rfl (by decide)) (by omega)
  have u4 : UsizeAt st'.data.dmem (off (reg m0 .rdi) 32) (g 26).toNat := hw (j := 4) rfl (by decide)
  have u5 : UsizeAt st'.data.dmem (off (reg m0 .rdi) 40) f.prods.length :=
    usize_ofNat (h22 ▸ hw (j := 5) rfl (by decide)) (by omega)
  have hc' := es_leaf hm (o := 48) (.inl rfl) hb1 stR.2 hred C.res.1.1 (by decide)
  rw [show off (reg m0 .rdi) 0 = reg m0 .rdi from BitVec.add_zero _] at u0
  refine .done _ ⟨e1, e2, σ, g 25, g 26, hpost, hng, H'.hole, H'.df,
    ⟨⟨⟨_, u0, u1, by rw [csOf_length]; exact u2, by rw [csOf_length], by omega, h25.1, h25.2⟩, hes⟩,
      ⟨⟨_, u3, by rw [off_off]; exact u4, by rw [off_off, psOf_length]; exact u5, by rw [psOf_length], by omega,
        h26.1, h26.2⟩, hps⟩, by simpa [scaledForm] using hc'.2⟩, u0, u3, by rw [H'.live]; rfl, ?_, ?_, h8⟩
  · by_cases h0 : f.coeffs.size = 0
    · exact .inl h0
    · refine .inr (H'.fresh C ?_ (by omega))
      rw [bl2, bl1, bufBlock, bufBlock, ite_eq_right (show 24 * f.coeffs.size ≠ 0 by omega)]
      exact List.mem_append_right _ (List.mem_singleton_self _)
  · by_cases h0 : f.prods.length = 0
    · exact .inl h0
    · refine .inr (H'.fresh C ?_ (by omega))
      rw [bl2, bufBlock, ite_eq_right (by omega)]
      exact List.mem_append_left _ (List.mem_singleton_self _)

end

end ProverAsm.Bus.X64.TableInputs.Scaled
