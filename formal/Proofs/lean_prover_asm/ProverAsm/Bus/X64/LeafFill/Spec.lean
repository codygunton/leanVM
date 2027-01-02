module

public import ProverAsm.Bus.X64.LeafFill.RowHead

/-!
# `LeafBlock::fill`: its contract

`fill_fn`: in every run that has its bytes, the pinned code meets its contract (`FillFn`). `fill_spec`: so it meets `FillSpec`, in the program's own run. It asks for the contracts of `posix_memalign` and `free`, and for 320 bytes of stack more than they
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
theorem run {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) (hS : Sr + 320 ≤ x.S) :
    Eventually ρ.tr (fun st ↦ Fin x st ∨ FailAt ρ (fillSite k) st) ⟨x.m0, Host.addrOf k⟩ := by
  have tail : ∀ {bf : Option (BitVec 64)} {g : Nat → BitVec 64} {st : MachineState}, At k x bf cd (CdQ x bf) g st →
      Eventually ρ.tr (fun st ↦ Fin x st ∨ FailAt ρ (fillSite k) st) st := fun h ↦
    (cd_step hr hp hx h).bindR fun _ ⟨_, h⟩ ↦ (fr_step hr hp hx hS lanes_size h).bindR fun _ ⟨_, h⟩ ↦ (fd_step hr hp hx h).bindR fun _ ⟨_, h⟩ ↦
      (ex_step hr hp hx h).bindR fun _ ⟨_, h⟩ ↦ (rows_loop hr hp hx rfl h).monoR fun _ h ↦ .inl h
  refine (start hr hp hx).bindR fun _ ⟨_, h⟩ ↦ (pw_step hr hp hx hS h).bindR fun _ h ↦ ?_
  rcases h with ⟨_, h⟩ | ⟨_, _, h⟩
  · exact tail h
  · refine (am_step hr hp hx h).bindR fun _ h ↦ ?_
    rcases h with ⟨_, h⟩ | h
    · exact tail h
    · exact .done _ (.inr h)

/-- **`LeafBlock::fill` in the run `ρ`**, with `S` bytes of stack: from `FillPre`, its stack, inputs and output the run's, it returns as `FillPost`, or the run is at `Stp`. -/
@[expose] def FillFn (ρ : RunCfg) (S : Nat) (Stp : MachineState → Prop) : Prop :=
  ∀ σ lb tp z0 out cols cs inputs m, FillPre ρ.rt S σ lb tp z0 out cols cs inputs m → ρ.OnStk S m → (∀ d a, inputs a → ρ.Rd d a) →
    (∀ d a, InRange (reg m .rdx) (24 * out.size) a → ρ.Rd d a ∧ ρ.Wr d a) →
    Eventually ρ.tr (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ FillPost ρ.rt S σ lb z0 out cols m st.data) ∨ Stp st)
      ⟨m, Kraken.label! fillLabel⟩

/-- **The end of the run is the contract's.** -/
theorem Fin.post (hx : Ok x) {st : MachineState} (hf : Fin x st) :
    st.pc = retOf x.m0 ∧ rspOf st.data = rspOf x.m0 + 8#64 ∧ FillPost x.rt x.S x.σ0 x.lb x.z0 x.out x.cols x.m0 st.data := by
  obtain ⟨hpc, hrsp, hsv, hsm, ⟨σ', hn, hb⟩, hax, hdx, hsl⟩ := hf
  refine ⟨hpc, hrsp, σ', ⟨rtPost_saved hsv fun _ h ↦ h, hn.inv, hn.live, hsm.mono fun q hq ↦ ?_, fun q hq ↦ ?_, hn.tail.1, hn.tail.2⟩, hn.own, hb, hax,
    by rw [hdx]; exact hx.len, hsl, hn.hole, hn.df⟩
  · have low : ∀ {q : BitVec 64}, (rspOf x.m0).toNat - x.S ≤ q.toNat → q.toNat < (rspOf x.m0).toNat → scratch x.m0 x.S q := fun h1 h2 ↦ by
      have := (lowStack_nat hx.pre.1 (Nat.zero_le x.S)).mpr ⟨h1, by omega⟩
      unfold LowStack at this
      exact this
    have hfb : x.fb.toNat = (rspOf x.m0).toNat - 320 := frame_nat hx.pre.1 hx.frame
    have hst : x.S ≤ (rspOf x.m0).toNat := hx.pre.1.1
    have hfr : 320 ≤ x.S := hx.frame
    rcases hq with hq | hq | (hq | hq) | (hq | hq) | hq
    · have h1 : x.fb.toNat ≤ q.toNat := hq.1
      have h2 : q.toNat < x.fb.toNat + 320 := hq.2
      exact .inr (.inl (low (by omega) (by omega)))
    · exact .inr (.inr (.inl hq))
    · exact .inl hq
    · exact .inr (.inr (.inr hq))
    · exact .inl hq
    · have h1 : (rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat - 320 := (lowStack_nat hx.pre.1 hx.frame).mp hq
      exact .inr (.inl (low (by omega) (by omega)))
    · exact .inr (.inr (.inr hq))
  · exact (hn.own q hq).imp_right .inl

/-- **`LeafBlock::fill` meets its contract** in every run, which ends at the call of `posix_memalign` that refused the coefficients' buffer (`FailAt`). -/
theorem fill_fn (hp : Placed code k) {ρ : RunCfg} {S Sr : Nat} (hh : ρ.Heap ρ.rt Sr) (hS : Sr + 320 ≤ S) : FillFn ρ S (FailAt ρ (fillSite k)) := by
  intro σ lb tp z0 out cols cs inputs m h h1 h2 h3
  let x : Ctx := ⟨ρ.rt, S, σ, lb, tp, z0, out, cols, cs, inputs, m⟩
  have hx : Ok x := ok_of h (Nat.le_trans (Nat.le_add_left _ _) hS)
  have hr : InRun ρ x Sr := ⟨hh, h1, h2, h3⟩
  have he : Kraken.label! fillLabel = Host.addrOf k := hp.label (j := 0) (by decide +kernel)
  rw [he]
  exact (run hr hp hx hS).monoR fun st hf ↦ hf.imp_left (Fin.post hx)

/-- The exit of `fill`'s refused allocation is a named stop. -/
theorem fillSite_exit {st : MachineState} (h : (fillSite k).exit st) : AllocStop st := h.elim (·.alloc) fun h ↦ ⟨.inl h.1, h.2⟩

/-- **`LeafBlock::fill` meets its contract** in the program's own run. -/
theorem fill_spec (hp : Placed code k) {rt : Runtime} {S Sr : Nat} (hmal : MallocSpec rt Sr) (hmem : PosixMemalignSpec rt Sr) (hfree : FreeSpec rt Sr) (hS : Sr + 320 ≤ S) :
    FillSpec rt S := by
  intro σ lb tp z0 out cols cs inputs m h
  refine Eventually.bind (fill_fn (ρ := seqCfg rt) hp (heap_seq hmal hmem hfree) hS σ lb tp z0 out cols cs inputs m h (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
    fun _ _ _ ↦ ⟨trivial, trivial⟩) fun st hf ↦ ?_
  rcases hf with hf | hf
  · exact .done _ (.inl hf)
  · refine hf.seq.mono fun st h ↦ .inr ?_
    have hf := fillSite_exit h
    refine ⟨?_, hf⟩
    rcases hf with h | h
    · exact ⟨_, by simp [stopEntries, handleAllocErrorLabel], h⟩
    · exact ⟨_, by simp [stopEntries, rawVecHandleErrorLabel], h.1⟩

end

#guard_axioms fill_fn
#guard_axioms fill_spec

end ProverAsm.Bus.X64.LeafFill
