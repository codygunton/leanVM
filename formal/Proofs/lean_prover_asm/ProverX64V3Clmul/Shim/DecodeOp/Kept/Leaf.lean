module

public import ProverX64V3Clmul.Shim.DecodeOp.Leaf
public import Elf.X64.Sym.Cfg.NoNew

/-!
# `decode_op`'s end, with no new data memory

`WalkKept`: no byte that the entry did not map becomes data memory, and the direction flag is kept. `Final` is `decode_op`'s end with it, and
`exit_final` gives it at a `ret` leaf. The namespace `Kept` has its own forms of the walks' theorems; the walks are the ones of `Shim/DecodeOp`.
-/

namespace ProverX64V3Clmul.Shim.DecodeOp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.End

@[expose] public section

/-- **What a walk keeps of the entry `m0`**: no byte the entry did not map becomes data memory
(`NoNew`), and the direction flag. -/
def WalkKept (m0 d : MachineData) : Prop := NoNew m0 d ∧ d.df = m0.df

theorem WalkKept.refl (m0 : MachineData) : WalkKept m0 m0 := ⟨NoNew.refl m0, rfl⟩

/-- **A walk's leaf keeps `WalkKept`**. -/
theorem WalkKept.of_match [Kraken.Labels] {m0 d m : MachineData} {env : Env} {S : SState}
    (h : WalkKept m0 d) (hwf : env.WFRo) (hmem : env.mem0 = d.dmem) (hdf : env.df = d.df)
    (hm : Match env S m) : WalkKept m0 m :=
  ⟨h.1.of_match hwf hmem hm, hm.df.trans (hdf.trans h.2)⟩

end

end ProverX64V3Clmul.Shim.DecodeOp

namespace ProverX64V3Clmul.Shim.DecodeOp.Kept

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.End

@[expose] public section

variable [Host]

/-- **`decode_op`'s end**: the return, RSP past the return address, the callee-saved registers and
data memory kept, memory changed only in the result and the frame (no byte the entry did not map
becomes data memory, the direction flag kept: `WalkKept`), and the result `decodeOp`'s on the record's words. -/
def Final (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Saved m st.data ∧
    SameOutside m.dmem st.data.dmem (fun a ↦ InRange (out m) 48 a ∨
      InRange (fbase m) frameSize a) ∧ WalkKept m st.data ∧
    StatusOpAt st.data.dmem (out m) (ProverAsm.Model.Shim.decodeOp ((List.range 12).map (w m)))

variable {k : Nat} {m0 : MachineData}

variable {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {s : MachineState}

/-- **A `ret` leaf is `decode_op`'s end**, given the result's bytes. -/
theorem exit_final (h : Pre k m0) (hrs : A.rs = stdRs) (hdirty : A.dirty.all (· == (0, 0, frameSize)) = true)
    (hA : At2 k m0 frameSize NoOut NoH A P g s) (hnn : WalkKept m0 s.data) {S : SState}
    {st' : MachineState} {a : Sym}
    (hm : Match (A.envAt k g s.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g s.data)))
    (hok : exitOk frameSize A.toCut S a [(0, 0, frameSize), (1, 0, 48)] = true)
    (hpost : StatusOpAt st'.data.dmem (out m0)
      (ProverAsm.Model.Shim.decodeOp ((List.range 12).map (w m0)))) :
    Final m0 st' := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  have hnn' : WalkKept m0 st'.data := hnn.of_match hA.wf rfl rfl hm
  refine ⟨h1, h2, h3, SameOutside.drop_unm h4 (fun q hq ↦ ?_) hnn'.1, hnn', hpost⟩
  rcases hq with hq | hq | hq | hq
  · obtain ⟨c, hc, b, sz, hb, hlo, hhi⟩ := hq
    replace hc : c = (0, 0, frameSize) ∨ c = (0, 0, frameSize) ∨ c = (1, 0, 48) := by
      rcases List.mem_append.mp hc with hc | hc
      · exact .inl (beq_iff_eq.mp (List.all_eq_true.mp hdirty c hc))
      · simpa using hc
    rw [show (A.envAt k g s.data).regions = _ from regions_std hrs hA.fixed s.data _] at hb
    have := h.fbase_toNat
    have := h.stack.1
    have := h.stack.2.1
    have hnwo := h.outNw
    unfold NoWrap at hnwo
    rcases hc with rfl | rfl | rfl <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at hb <;> obtain ⟨rfl, -⟩ := hb <;> simp only at hlo hhi
    · exact .inl (.inr (by rw [inRange_iff (by omega)]; omega))
    · exact .inl (.inr (by rw [inRange_iff (by omega)]; omega))
    · exact .inl (.inl (by rw [inRange_iff (by omega)]; omega))
  · exact hq.elim
  · exact hq.elim
  · exact .inr hq

end

end ProverX64V3Clmul.Shim.DecodeOp.Kept
