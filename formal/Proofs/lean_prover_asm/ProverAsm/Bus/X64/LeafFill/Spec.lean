module

public import ProverAsm.Bus.X64.LeafFill.RowHead

/-!
# `LeafBlock::fill`: its contract

`fill_spec`: the pinned code meets `FillSpec`. It asks for the contracts of `posix_memalign` and `free`, and for 320 bytes of stack more than they
take. The run returns with the model's `fill` in the output, or stops at a refused allocation (`AllocStop`).
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Bus.LeafBlockFill (code)

public section

variable [Host] {k : Nat} {x : Ctx}

/-- **The precondition is what the proof uses.** -/
theorem ok_of {rt : Runtime} {S : Nat} {σ : RtState} {lb : ProverAsm.Model.Bus.Leaves.LeafBlock} {tp : BitVec 64} {z0 : Nat}
    {out : Array (Option E)} {cols : List (List K)} {cs : List (BitVec 64)} {inputs : BitVec 64 → Prop} {m : MachineData}
    (h : FillPre rt S σ lb tp z0 out cols cs inputs m) (hS : 320 ≤ S) : Ok ⟨rt, S, σ, lb, tp, z0, out, cols, cs, inputs, m⟩ := by
  obtain ⟨hpre, ⟨hblk, hcols⟩, hz0, hlen, hsl, hnc, hreg, hinp, hcr, hro, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨hoff, hown, hgot⟩ := hreg.1 _ (List.mem_singleton_self _)
  have hst := hpre.1
  refine ⟨hpre, hcr.2, hcr.1, hS, hinp, hsl, fun i hi ↦ ⟨hown i hi, fun hc ↦ ?_⟩, hgot, hblk, h1, h2, h3, h4, hcols, h5, h6, hz0, hlen, hnc, h8, h7, h9, h10,
    hro⟩
  have hi : i < 24 * out.size := hi
  have hc : scratchRet m S (off (reg m .rdx) i) := hc
  have hnw : NoWrap (reg m .rdx) (24 * out.size) := hsl.1
  have h1 := (scratchRet_nat hst).mp hc
  have h2 := frame_nat (F := S) hst (Nat.le_refl _)
  have h3 : Apart (reg m .rdx) (24 * out.size) (rspOf m - BitVec.ofNat 64 S) (S + 8) := hoff.2
  unfold NoWrap at hnw
  unfold Apart at h3
  rw [show (off (reg m .rdx) i).toNat = (reg m .rdx).toNat + i from toNat_add_ofNat _ _ (by omega)] at h1
  rw [h2] at h3
  have := hst.1
  omega

/-- **The whole run.** -/
theorem run (hp : Placed code k) (hx : Ok x) {Sr : Nat} (hmem : PosixMemalignSpec x.rt Sr) (hfree : FreeSpec x.rt Sr) (hS : Sr + 320 ≤ x.S) :
    Eventually (step1 Host.exe) (fun st ↦ Fin x st ∨ AllocStop st) ⟨x.m0, Host.addrOf k⟩ := by
  have tail : ∀ {bf : Option (BitVec 64)} {g : Nat → BitVec 64} {st : MachineState}, At k x bf cd (CdQ x bf) g st →
      Eventually (step1 Host.exe) (fun st ↦ Fin x st ∨ AllocStop st) st := fun h ↦
    (cd_step hp hx h).bind fun _ ⟨_, h⟩ ↦ (fr_step hp hx hfree hS lanes_size h).bind fun _ ⟨_, h⟩ ↦ (fd_step hp hx h).bind fun _ ⟨_, h⟩ ↦
      (ex_step hp hx h).bind fun _ ⟨_, h⟩ ↦ (rows_loop hp hx rfl h).mono fun _ h ↦ .inl h
  refine (start hp hx).bind fun _ ⟨_, h⟩ ↦ (pw_step hp hx hmem hS h).bind fun _ h ↦ ?_
  rcases h with ⟨_, h⟩ | ⟨_, _, h⟩
  · exact tail h
  · refine (am_step hp hx h).bind fun _ h ↦ ?_
    rcases h with ⟨_, h⟩ | h
    · exact tail h
    · exact .done _ (.inr h)

/-- **`LeafBlock::fill` meets its contract.** -/
theorem fill_spec (hp : Placed code k) {rt : Runtime} {S Sr : Nat} (hmem : PosixMemalignSpec rt Sr) (hfree : FreeSpec rt Sr) (hS : Sr + 320 ≤ S) :
    FillSpec rt S := by
  intro σ lb tp z0 out cols cs inputs m h
  have hx := ok_of h (by omega)
  rw [show Kraken.label! fillLabel = Host.addrOf (k + 0) from hp.label (by decide +kernel)]
  refine (run hp hx hmem hfree hS).mono fun st hf ↦ ?_
  rcases hf with ⟨hpc, hrsp, hsv, hsm, ⟨σ', hn, hb⟩, hax, hdx, hsl⟩ | hf
  · refine .inl ⟨hpc, hrsp, σ', ⟨rtPost_saved hsv fun _ h ↦ h, hn.inv, hn.live, hsm.mono fun q hq ↦ ?_, fun q hq ↦ ?_, hn.tail.1, hn.tail.2⟩, hn.own, hb, hax,
      by rw [hdx]; exact hx.len, hsl, hn.hole, hn.df⟩
    · have low : ∀ {q : BitVec 64}, (rspOf m).toNat - S ≤ q.toNat → q.toNat < (rspOf m).toNat → scratch m S q := fun h1 h2 ↦ by
        have := (lowStack_nat hx.pre.1 (Nat.zero_le S)).mpr ⟨h1, by omega⟩
        unfold LowStack at this
        exact this
      have hfb : (rspOf m - BitVec.ofNat 64 320).toNat = (rspOf m).toNat - 320 := frame_nat hx.pre.1 hx.frame
      have hst : S ≤ (rspOf m).toNat := hx.pre.1.1
      rcases hq with hq | hq | (hq | hq) | (hq | hq) | hq
      · have h1 : (rspOf m - BitVec.ofNat 64 320).toNat ≤ q.toNat := hq.1
        have h2 : q.toNat < (rspOf m - BitVec.ofNat 64 320).toNat + 320 := hq.2
        exact .inr (.inl (low (by omega) (by omega)))
      · exact .inr (.inr (.inl hq))
      · exact .inl hq
      · exact .inr (.inr (.inr hq))
      · exact .inl hq
      · have h1 : (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 320 := (lowStack_nat hx.pre.1 hx.frame).mp hq
        exact .inr (.inl (low (by omega) (by omega)))
      · exact .inr (.inr (.inr hq))
    · exact (hn.own q hq).imp_right .inl
  · refine .inr ⟨?_, hf⟩
    rcases hf with h | h
    · exact ⟨_, by simp [stopEntries, handleAllocErrorLabel], h⟩
    · exact ⟨_, by simp [stopEntries, rawVecHandleErrorLabel], h.1⟩

end

#guard_axioms fill_spec

end ProverAsm.Bus.X64.LeafFill
