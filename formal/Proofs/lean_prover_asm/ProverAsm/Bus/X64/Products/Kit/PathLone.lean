module

public import ProverAsm.Bus.X64.Products.Kit.Path
public import ProverAsm.Bus.X64.Products.Kit.TaskWalk
public import ProverAsm.Bus.X64.Products.Kit.Lone
import ProverAsm.Bus.X64.Products.Kit.PathSite
import ProverAsm.Bus.X64.Products.Kit.Heap
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Heavy

/-!
# A stretch whose state has `IN_TASK` set

`Path.twin`: the stretch goes on, at the twin of a state, over a walk that writes the frame alone. `Path.lone`: over a trampoline's call by the one thread, whose claims write one block that the stretch does not hold.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.RowText ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Runtime.X64.DispSite
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

public section

variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T f f' : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 m m' : MachineData}
  {ps : BitVec 64} {t : PsArgs} {L L1 : List (Nat × Nat)} {hold : List (BitVec 64 × Nat)} {h0 : MachineData} {lines : Nat → BitVec 64 × Nat} {l1 l2 : List (BitVec 64 × Nat)} {pv : VecHdr}
  {sp : Sponge} {bytes : List UInt8} {st : MachineState} {vt : Label}

local notation "Path'" => Path rt S σ T pool wp tb cell sc blocks W m0 ps t
local notation "it" => tb + addrOf inTaskDtpoffLabel

/-- **The stretch over writes to the frame.** -/
theorem Path.twin (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hps : PsIn rw ps t) (P : Path' L hold h0 lines f l1 l2 σ' pv sp bytes m) (hk : KeptAt rt S σ T pool wp tb cell sc f' blocks W m0 σ' lines (l1 ++ pv.block 1 ++ l2) m')
    (hb : reg m' .rbp = reg m .rbp) (h13 : reg m' .r13 = reg m .r13) (hf : FrSame m0 L1 m.dmem m'.dmem) (hL : within L1 L = true) (hs : ∀ q, ¬ scratchRet m0 S q → m'.dmem.get? q = m.dmem.get? q) : Path' L hold h0 lines f' l1 l2 σ' pv sp bytes m' := by
  refine ⟨hk, hb.trans P.rbp, h13.trans P.r13, P.frame.into hf hL, P.sub, P.own.trans fun b hb q hq ↦ hs q (P.kept.own_stk H (P.mem hb) hq), ?_⟩
  refine ProverAsm.Bus.X64.Products.Frame.TranscriptIn.keep P.tr (fun q ⟨r, hr, hq⟩ ↦ hs q ?_) (ProverAsm.Transcript.X64Tier.ProverStateAt.live P.tr.2)
  rcases ps_blocks hps hr with hr | hr
  · exact fun hx ↦ H.stk_blocks hx (inl_reg ⟨r, hr, hq⟩)
  · exact P.kept.own_stk H (List.mem_append_left _ (List.mem_append_right _ hr)) hq

set_option maxHeartbeats 1000000 in
/-- **The stretch over a trampoline's call by the one thread.** `m` is the twin of the state `st` at the call; the claims write the block `b`. -/
theorem Path.lone (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hps : PsIn rw ps t) (hop : ∀ b ∈ openBlocks t.heap, b ∈ σ.live) (P : Path' L hold h0 lines (depth m0 + 8) l1 l2 σ' pv sp bytes m)
    (V : SiteHome S σ T pool wp tb cell sc blocks rw m0 vt) (hT : T = 1) (hS : Sd + 3184 ≤ S) (tw : Twin it st.data m) (h1 : (st.data.dmem.get? it).isSome) {job : Job} {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    {eff : Claim → DataMem → DataMem} (hsp : JobSpecTo (fun _ ↦ False) rt Sd T sc.tbs sc.off job cell Inv J (fun _ _ ↦ True) eff Eq (fun _ ↦ [])) (hpc : st.pc = job.entry) (hdi : reg st.data .rdi = job.data)
    (hsi : (reg st.data .rsi).toNat = 0) (hdx : (reg st.data .rdx).toNat = job.tasks) (h0' : 0 < job.tasks) (hInv : Inv st.data.dmem) (hJ : ∀ q, J q → ¬ scratchRet m Sd q ∧ OffRt σ' T sc.tbs sc.off lines q) {Wr : BitVec 64 → Prop}
    (hW : SameOutside st.data.dmem (eff ⟨0, job.tasks, 0⟩ st.data.dmem) Wr) {b : BitVec 64 × Nat} (hb : b ∈ l1 ++ l2) (hn : b ∉ hold) (hWb : ∀ q, Wr q → InRange b.1 b.2 q) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ (st'.data.dmem.get? it).isSome ∧
      (∀ q, Mine S rw (l1 ++ pv.block 1 ++ l2) m0 q → ¬ scratch m Sd q → st'.data.dmem.get? q = (eff ⟨0, job.tasks, 0⟩ st.data.dmem).get? q) ∧
      ∃ σ1 l1', ∀ u, Twin it st'.data u → Path' L hold h0 l1' (depth m0) l1 l2 σ1 pv sp bytes u ∧ FrSame m0 [] m.dmem u.dmem ∧ OwnSame hold m.dmem u.dmem) st := by
  have hd := H.depth
  have hr := H.rsp
  have mid : ∀ x ∈ l1 ++ l2, x ∈ l1 ++ pv.block 1 ++ l2 := fun x hx ↦ (List.mem_append.mp hx).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  have hbm := mid b hb
  have hS' : Sd + (depth m0 + 8) ≤ S := by omega
  refine (P.kept.lone H V hT hS tw h1 hsp hpc hdi hsi hdx h0' hInv hJ hW fun q hq ↦ .inr (.inr ⟨b, hbm, hWb q hq⟩)).mono fun st' ⟨e1, e2, e3, e4, σ1, l1', e5⟩ ↦
    ⟨e1, e2, e3, fun q hq hs ↦ e4 q hs (P.kept.mine H (by omega) hq).2.1, σ1, l1', fun u hu ↦ ?_⟩
  obtain ⟨k1, hsame⟩ := e5 u hu
  have f1 : FrSame m0 [] m.dmem u.dmem := fun i hi _ ↦ by
    have hv : (gf m0 i).toNat = (rspOf m0).toNat - depth m0 + i := H.gf_nat (by omega)
    refine hsame _ fun hx ↦ hx.elim (fun hx ↦ P.kept.stk_keep_disp H hS' (by omega) (by omega) hx) fun hx ↦ P.kept.own_stk H hbm (hWb _ hx) (H.slot_stk (by omega))
  have own : ∀ b' ∈ l1 ++ pv.block 1 ++ l2, b' ≠ b → ∀ q, InRange b'.1 b'.2 q → u.dmem.get? q = m.dmem.get? q := fun b' hb' hne q hq ↦ hsame q fun hx ↦
    hx.elim (P.kept.own_keep_disp H hS' hb' hq) fun hx ↦ hne (own_eq P.kept hb' hbm hq (hWb q hx))
  have pc : ∀ x ∈ pv.block 1, x ≠ b := fun x hx e ↦ by
    have h1 := List.nodup_append.mp (own_nodup P.kept)
    have h2 := List.nodup_append.mp h1.1
    exact (List.mem_append.mp hb).elim (fun h ↦ h2.2.2 b h x hx e.symm) fun h ↦ h1.2.2 x (List.mem_append_right _ hx) b h e
  have pin : ∀ x ∈ pv.block 1, x ∈ l1 ++ pv.block 1 ++ l2 := fun x hx ↦ List.mem_append_left _ (List.mem_append_right _ hx)
  have o1 : OwnSame hold m.dmem u.dmem := fun b' hb' q hq ↦ own b' (P.mem hb') (fun e ↦ hn (e ▸ hb')) q hq
  refine ⟨⟨k1, ?_, ?_, P.frame.into f1 rfl, P.sub, P.own.trans o1, ?_⟩, f1, o1⟩
  · exact ((hu.regs _).trans ((e2 _ rfl).trans (tw.regs _).symm)).trans P.rbp
  · exact ((hu.regs _).trans ((e2 _ rfl).trans (tw.regs _).symm)).trans P.r13
  refine ProverAsm.Bus.X64.Products.Frame.TranscriptIn.keep P.tr (fun q ⟨r, hr, hq⟩ ↦ ?_) fun c hc ↦ (ps_split hc).elim (fun hc ↦ k1.own.live c (pin c hc)) fun hc ↦ open_live H hps hop k1 c hc
  rcases ps_blocks hps hr with hr | hr
  · refine hsame q fun hx ↦ hx.elim (fun hx ↦ ?_) fun hx ↦ P.kept.own_rw H hbm (hWb q hx) ⟨r, hr, hq⟩
    exact rw_keep_disp H P.kept hS' ⟨r, hr, hq⟩ hx
  · exact own r (pin r hr) (pc r hr) q hq

end

end ProverAsm.Bus.X64.Products.Kit

#guard_axioms ProverAsm.Bus.X64.Products.Kit.Path.lone
#guard_axioms ProverAsm.Bus.X64.Products.Kit.Path.twin
