module

public import ProverAsm.Contract.Prove.Assembly
public import ProverAsm.Contract.Prove.PublishEntry
import ProverAsm.Heavy

/-!
# `layout_of`'s stretch from `prove_execution`'s entry, with the image alone held

`ExecEntry.layout_stage`: from the state at 69 to 118 or 112, with `LayoutOfFormatSpec` for the callee. That contract reads the image, so the stretch runs at a runtime that
holds the image's fixed bytes. Its ends are stated at the runtime itself. Nothing is held of the pool, so the pool may be set up or not.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Orch (Execution Blocks)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 headPre_of headRepr_run scratch_ret frame_in)

@[expose] public section

/-- The image's fixed bytes, held as in the memory `d`, the runtime at `σ`. -/
def fixedHold [Kraken.Labels] (σ : RtState) (d : DataMem) : HoldSet := ⟨InRegions proveImage.fixed, [], d, σ.tls, σ.thr⟩

end

public section

variable [Host] {Block : Type} {rt : Runtime} {V : ExecVocab} {tb : BitVec 64} {off S Sl k : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
  {bl ebl kbl : List HeapBlock} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat} {σ : RtState} {H : BitVec 64 → Prop} {mx d : MachineData}

/-- **From directive 69 to 118 or 112**, or an allocation failure. -/
theorem ExecEntry.layout_stage (E : ExecEntry rt V tb off (S + hF.P + 8) x program bl e ks ebl kbl ρ σ H mx) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hSl : Sl ≤ S) (hlo : LayoutOfFormatSpec rt Sl) (hA : At69 mx d) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 118) ∧ LayoutOfFragOk rt (S + 8) σ proveLayoutOfLoc d st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧ LayoutOfFragErr rt (S + 8) σ proveLayoutOfLoc d st.data) ∨ AtStop st) ⟨d, Host.addrOf (k + 69)⟩ := by
  obtain ⟨_, _, hh, -, -⟩ := headPre_of (headRepr_run Block) E.pre
  have hrt := E.pre.1.1
  have byte : ∀ {q}, InRegions proveImage.fixed q → InRegions (imageRegions proveImage tb) q ∧ (mx.dmem.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧
      ¬ scratchRet mx (S + hF.P + 8) q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun {q} ⟨r, hr, hq⟩ ↦
    ⟨⟨r, fixed_region hr, hq⟩, (E.image.byte (fixed_region hr) hq).1, (E.image.byte (fixed_region hr) hq).2.1, fun l hl i hi hx ↦
      E.image.link.link.got r (List.mem_append_left _ hr) l hl i hi (BarFix.one hx ▸ hq), (E.image.byte (fixed_region hr) hq).2.2.2.1, (E.image.byte (fixed_region hr) hq).2.2.2.2⟩
  have hH : HeldAt (fixedHold σ mx.dmem) (S + hF.P + 8) σ mx := {
    same := fun _ _ ↦ rfl
    mapped := fun q hq _ ↦ (byte hq).2.1
    hole := fun q hq hx ↦ absurd (byte hq).2.1 (fun hs ↦ isNone_not_some (E.image.hole q hx) hs)
    own := fun q hq _ ↦ (byte hq).2.2.1
    vis := fun b hb _ i hi hq ↦ (byte hq).2.2.2.2.2 b hb (inRange_offset hi)
    hid := fun b hb ↦ absurd hb List.not_mem_nil
    disj := hrt.2.2.1.2.1
    threads := ⟨rfl, rfl⟩
    stack := fun q hq ↦ (byte hq).2.2.2.2.1
    got := fun l hl i hi hq ↦ (byte hq).2.2.2.1 l hl i hi (inRange_self (by decide)) }
  have holds : ∀ {I : Image}, I.Sub proveImage → HoldsImage I (fixedHold σ mx.dmem) := fun {I} hs ↦ {
    link := E.image.link.link.of_sub hs
    file := E.image.file.of_sub hs
    held := fun r hr q hq ↦ by
      have hx : InRegions proveImage.fixed q := ⟨r, hs.fixed hr, hq⟩
      exact ⟨hx, hole_isSome E.image.hole (byte hx).2.1⟩ }
  have hstk : ∀ {q}, Fragment.InFrag d 2888 q → ¬ (fixedHold σ mx.dmem).F q := fun hq hf ↦ (byte hf).2.2.2.2.1 (hA.stack hh rfl (Nat.zero_le _) (.inr hq))
  have hobj : ∀ o ∈ [((reg mx .rdi, 296) : HeapBlock), (reg mx .rsi, 216), (reg mx .rdx, 296), (reg mx .rcx, 24), (reg mx .r8, 48)], ∀ q, InRange o.1 o.2 q →
      ¬ (fixedHold σ mx.dmem).F q := fun o ho q hq hf ↦ E.objs o ho q hq (byte hf).1
  have hex : execAt d = reg mx .rdx := by
    show BitVec.ofNat 64 (wordOf d.dmem (rspOf d + BitVec.ofNat 64 192) 8) = _
    rw [hA.exec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsi : reg d .rsi = reg mx .rsi := hA.args .rsi (by simp)
  refine (layoutOfFrag_held hp (by omega) (layoutOfSpec_format hlo (holds layout_sub_prove) (holds format_sub_prove)) (E.at69 hA) (heldAt_69 hh hH hA)
    (fun i hi ↦ hstk (inRange_offset hi)) fun r hr i hi hf ↦ ?_).mono fun st hs ↦ ?_
  · have hr' : r = (frameAt d 2432, 208) ∨ r = (frameAt d 480, 48) ∨ r = (reg d .r14, 16) ∨
        r = (Statement.Commit.off (reg d .rsi) 16, 8) ∨ r = (Statement.Commit.off (execAt d) 24, 224) := by
      simpa [proveLayoutOfLoc, execReads] using hr
    rcases hr' with rfl | rfl | rfl | rfl | rfl
    · exact hstk (inFrag_slot (o := 2432) (n := 208) (by decide) hi) hf
    · exact hstk (inFrag_slot (o := 480) (n := 48) (by decide) hi) hf
    · dsimp only at hi hf
      rw [hA.r14] at hf
      exact hobj (reg mx .rdi, 296) (by simp) _ (inRange_offset (by omega)) hf
    · dsimp only at hi hf
      rw [hsi, Statement.Commit.off, Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add] at hf
      exact hobj (reg mx .rsi, 216) (by simp) _ (inRange_offset (by omega)) hf
    · dsimp only at hi hf
      rw [hex, Statement.Commit.off, Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add] at hf
      exact hobj (reg mx .rdx, 296) (by simp) _ (inRange_offset (by omega)) hf
  · rcases hs with ⟨hpc, σ1, hok, -⟩ | ⟨hpc, σ1, ⟨bs, he⟩, -⟩ | hs
    · exact .inl ⟨hpc, σ1, hok⟩
    · exact .inr (.inl ⟨hpc, σ1, bs, he⟩)
    · exact .inr (.inr hs)

end

#guard_axioms ExecEntry.layout_stage

end ProverAsm.Contract.Prove.EntryImage
