module

public import ProverX64V3Clmul.Shim.ProveJoin.LateTail.Steps
public import ProverX64V3Clmul.Shim.Spec
import ProverX64V3Clmul.Shim.Drop.Compiled.Spec
import ProverAsm.Heavy

/-!
# The drops before the return of `prove_execution`: a call of a drop glue

`glue_step`: after a leaf at a drop glue whose value is in the frame, and which frees the first of the held blocks.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateTail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverX64V3Clmul.Shim.ProveJoin.LateClaims (Here within)
open ProverAsm.Bus.X64.BodyKit (KeptAt Home Seen own_live own_nodup inRange_lt' frOf OwnSame stk_ret)
open ProverX64V3Clmul.DropGlue (GluePost)
open ProverX64V3Clmul.KeccakGkr (eraseAll InBlocks)

set_option linter.unusedSectionVars false
set_option Elab.async false

@[expose] public section

/-- **What a drop glue has at its call**, for the `n` bytes at `o` of the frame and the blocks `bl`; `d0` is the memory at the start of the drops. -/
structure GlueAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData) (o n : Nat) (bl : List (BitVec 64 × Nat)) (d0 : DataMem) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  rule : CallRule m
  obj : Shim.CallerObjs σ m S [(fr m0 o, n)]
  got : GotApart (fr m0 o) n
  nodup : bl.Nodup
  live : ∀ b ∈ bl, b ∈ σ.live ∧ 0 < b.2
  off : ∀ b ∈ bl, ∀ i < b.2, ¬ InRange (fr m0 o) n (b.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)
  frame : ∀ i < 2888, m.dmem.get? (fr m0 i) = d0.get? (fr m0 i)
  same : ∀ b ∈ bl, ∀ q, InRange b.1 b.2 q → m.dmem.get? q = d0.get? q

end

public section

/-- Erasing blocks that are each once in a list. -/
theorem mem_erased {ds l : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} (h : l.Nodup) : b ∈ eraseAll ds l ↔ b ∈ l ∧ b ∉ ds :=
  ⟨ProverX64V3Clmul.Shim.Drop.Compiled.mem_eraseAll_nodup h, fun h ↦ ProverX64V3Clmul.KeccakGkr.mem_eraseAll h.1 h.2⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {k i n : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {d0 : DataMem} {own b1 : List (BitVec 64 × Nat)}

local notation "Here'" => Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 [] d0

variable (H : Home rt S σ T pool wp tb cell sc blocks [] W m0)
include H

/-- **A call of a drop glue**, which frees the held blocks `b1`. -/
theorem glue_step (hSr : Sr + 2888 + 112 ≤ S) (h : Here' i (b1 ++ own) (b1 ++ own) σ' st) {lab : Label} {rs : List (BitVec 64 × Nat)} {E : Env} {regs : List (Reg64 × Sym)}
    (G : Got S m0 rs E k (into lab n [] regs [] []) st.data.dmem s0 st') (K : KeptAt rt S σ T pool wp tb cell sc 2944 blocks W m0 σ' lines' (b1 ++ own) st'.data) {o sz : Nat} (ho : o + sz ≤ 2888) (h0 : 0 < sz)
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (hspec : Spec (Kraken.label! lab) P Q) (hP : GlueAt rt Sr σ' m0 o sz b1 d0 st'.data → P st'.data)
    (hQ : ∀ m', Q st'.data m' → GluePost rt Sr σ' b1 st'.data m' ∧ HoleKept st'.data m')
    (cont : ∀ st'' σ'', Here' n own own σ'' st'' → (∀ r, calleeSaved r = true → reg st''.data r = reg st'.data r) → Eventually (step1 Host.exe) R st'') : Eventually (step1 Host.exe) R st' := by
  have h1 := H.rsp
  have hnd := own_nodup K
  have hlnd : σ'.live.Nodup := by
    refine List.Pairwise.imp_of_mem (fun {b b'} hb _ hap e ↦ ?_) K.la.2.1
    subst e
    have := (K.la.2.2 b hb).2.2.2.2.1
    unfold Apart at hap
    omega
  have fl : ∀ q, InRange (fr m0 o) sz q → ∃ j < 2888, q = fr m0 j := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact ⟨o + j, by omega, (fr_add m0 o j).symm⟩
  have frsp : (rspOf st'.data).toNat = (rspOf m0).toNat - 2944 := by rw [K.rsp, H.sub (by omega)]
  have foff : ∀ j < 2888, ¬ scratchRet st'.data Sr (fr m0 j) := fun j hj hx ↦ by
    have h4 := H.xgf_nat (o := j) (by omega)
    unfold scratchRet at hx
    have hs : (rspOf st'.data - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 2944 - Sr := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), frsp]
    rw [inRange_iff (by rw [hs]; omega), hs] at hx
    omega
  have sub : ∀ b ∈ b1, b ∈ b1 ++ own := fun b hb ↦ List.mem_append_left _ hb
  have bsame := LateClaims.same_leaf H h (fun _ hb ↦ hb) G rfl
  have fsame := LateClaims.frSame_add h.frame G.frame (L := []) rfl
  have wr : NoWrap (fr m0 o) sz := by
    have h4 := H.xgf_nat (o := o) (by omega)
    unfold NoWrap
    omega
  have hst : ∀ q, InRange (fr m0 o) sz q → scratchRet m0 S q := fun q hq ↦ let ⟨j, hj, e⟩ := fl q hq; e ▸ H.xslot_stk (by omega)
  refine rt_step H hspec hSr K G.pc.1 (fun h1 h2 ↦ hP ⟨h1, h2, fun r hr ↦ ?_, fun l hl i hi hq ↦ H.rt.2.2.2.2.2 l hl i hi (hst _ hq), (List.nodup_append.mp hnd).1,
    fun b hb ↦ ⟨K.own.live b (sub b hb), (own_live K (sub b hb)).2.2.2.2.1⟩, fun b hb i hi ↦ ⟨fun hx ↦ K.own_stk H (sub b hb) (inRange_lt' hi) (hst _ hx),
      fun hx ↦ K.own_stk H (sub b hb) (inRange_lt' hi) (stk_ret H (K.callee_ret H (by omega) (by omega) hx))⟩, fun i hi ↦ fsame i hi fun _ hr ↦ absurd hr List.not_mem_nil, fun b hb ↦ bsame b (sub b hb)⟩) G.reach fun m' hq ↦ ?_
  · rw [List.mem_singleton.mp hr]
    refine ⟨fun i hi ↦ K.stk_map H (hst _ (inRange_lt' hi)), wr, fun i hi ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
    · have hs := hst _ (inRange_lt' hi)
      exact (K.back (.inl hx)).elim (H.stk_rt hs).2 fun ⟨r, hr, hin⟩ ↦ H.stk_blocks hs ⟨r, List.mem_append_right _ hr, hin⟩
    · obtain ⟨j, hj, e⟩ := fl _ (inRange_lt' hi)
      exact foff j hj (e ▸ hx)
  · obtain ⟨⟨σ'', hp, hlv, hdf⟩, hh⟩ := hQ m' hq
    have hfil : (b1 ++ own).filter (· ∉ b1) = own := by
      rw [List.filter_append, List.filter_eq_nil_iff.mpr (by simp), List.nil_append]
      exact List.filter_eq_self.mpr fun b hb ↦ by
        simp only [decide_eq_true_eq]
        exact fun hx ↦ (List.nodup_append.mp hnd).2.2 b hx b hb rfl
    refine ⟨σ'', _, _, b1, [], own, [], hp, hh, hdf, fun b ↦ ?_, sub, fun q hq ↦ .inl hq, fun q hq _ ↦ hq, fun _ hq ↦ hq, fun _ hb ↦ absurd hb List.not_mem_nil,
      fun b hb ↦ .inl ⟨List.mem_append_right _ hb, fun hx ↦ (List.nodup_append.mp hnd).2.2 b hx b hb rfl⟩, (List.nodup_append.mp hnd).2.1, fun st'' e hk A ↦ ?_⟩
    · rw [hlv, mem_erased hlnd]; simp
    · subst e
      rw [hfil] at A
      exact cont st'' σ'' ⟨A.pc.trans G.pc.2, hk, LateClaims.frSame_add fsame A.frame rfl, (bsame.sub fun _ hb ↦ List.mem_append_right _ hb).trans A.blocks, A.reach⟩ A.regs

end

#guard_axioms glue_step

end

end ProverX64V3Clmul.Shim.ProveJoin.LateTail
