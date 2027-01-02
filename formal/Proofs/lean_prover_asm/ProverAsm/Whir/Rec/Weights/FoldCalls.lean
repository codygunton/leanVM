module

public import ProverAsm.Whir.Rec.Weights.FoldKit
public import ProverAsm.Whir.Rec.Kit.Heap
public import ProverAsm.Whir.Rec.Kit.Stage
public import ProverAsm.Whir.Rec.Kit.Plain
import ProverAsm.Runtime.Mono
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Heavy

/-!
# The folded rows: the library calls, as steps of a stretch

- `alloc_mid`: `__rust_alloc`, which refuses or hands out a new held block.
- `copy_mid`: `memcpy` from a part of a held block into another held block that is not followed.
- `free_mid`: `free` of a held block that is not followed.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Statement.Whir

set_option linter.unusedSectionVars false

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop}

/-- **A call of `__rust_alloc`** at directive `i`, for `n` bytes at a multiple of 8. -/
theorem alloc_mid (halloc : RustAllocSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hSr : Sr + (recFrame + 8) ≤ S) {i : Nat}
    (hi : (i, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length)
    (hM : Way rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 (recFrame + 8) σ' lines own L st.data) (hpc : st.pc = Kraken.label! rustAllocLabel) (hret : retOf st.data = Host.addrOf (k + (i + 1)))
    (hr : Reaches s0 st) {n : Nat} (hn : 0 < n) (hdi : (reg st.data .rdi).toNat = n) (hsi : reg st.data .rsi = BitVec.ofNat 64 8)
    (refused : ∀ st' σ'', Way rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines own L st'.data → st'.pc = Host.addrOf (k + (i + 1)) → reg st'.data .rax = 0 →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → (∀ st'', Reaches st' st'' → RefusedExit st'' → StageStop (recStage k) s0 st'') → Eventually (step1 Host.exe) R st')
    (cont : ∀ st' σ'', Way rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines ((reg st'.data .rax, n) :: own) L st'.data → st'.pc = Host.addrOf (k + (i + 1)) → reg st'.data .rax ≠ 0 →
      (reg st'.data .rax).toNat % 8 = 0 → (reg st'.data .rax, n) ∉ own → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hk := hM.kept
  have hsi' : (reg st.data .rsi).toNat = 8 := by rw [hsi]; rfl
  refine lib_step (halloc σ') hpc ⟨hk.rtPre H (by omega) hSr, by rw [hdi]; exact hn, by rw [hsi']; exact ⟨3, rfl⟩, hk.rule H (by decide) (by omega)⟩ hr fun st2 hpc2 hsp2 hq2 hr12 hr2 ↦ ?_
  obtain ⟨⟨σ2, hal⟩, hdf2⟩ := hq2
  rw [hdi, hsi'] at hal
  obtain ⟨hf2, hs2, hsv2, hcase⟩ := alloc_back H hAr hk (by decide) hSr hal hdf2 (ProverAsm.Whir.Rec.OpenLater.rsp_ret hk.rsp hsp2)
  have hf := hM.frame.trans hf2
  rw [List.append_nil] at hf
  have hs := hM.same.trans (hs2.sub fun b hb ↦ List.mem_cons_of_mem _ (hM.sub b hb))
  have hps := hM.state.trans (hs2.sub fun b hb ↦ List.mem_singleton.mp hb ▸ List.mem_cons_self)
  rcases hcase with ⟨h0, hk2⟩ | ⟨h0, hal8, hno, hk2⟩
  · exact refused st2 σ2 ⟨⟨hk2, hf, hs, hM.sub⟩, hps⟩ (hpc2.trans hret) h0 hsv2 hr2 fun st'' h1 h2 ↦ rec_lib (fails := (· = 0)) hi rfl hr hpc hret hr12 hpc2 hsp2 h0 h1 h2
  · refine cont st2 σ2 ⟨⟨hk2, hf, hs, fun b hb ↦ List.mem_cons_of_mem _ (hM.sub b hb)⟩, hps⟩ (hpc2.trans hret) h0 hal8 hno hsv2 hr2

/-- **A call of `free`** with the held block `b`. -/
theorem free_mid (hfree : FreeSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hSr : Sr + (recFrame + 8) ≤ S) {b : BitVec 64 × Nat}
    (hM : Way rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 (recFrame + 8) σ' lines (b :: own) L st.data) (hsub : ∀ x ∈ own1, x ∈ own) (hdi : reg st.data .rdi = b.1)
    (hpc : st.pc = Kraken.label! "free") (hr : Reaches s0 st)
    (cont : ∀ st' σ'', Way rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines own L st'.data → st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hnd := List.nodup_cons.mp (own_nodup hM.kept.own hM.kept.la)
  refine free_step (p := b.1) (n := b.2) hfree H hAr hM.kept (by decide) (by decide) hSr List.mem_cons_self hdi hpc hr (own' := own) (fun x hx ↦ ⟨List.mem_cons_of_mem _ hx, fun he ↦ hnd.1 ((show x = b from he) ▸ hx)⟩) hnd.2
    fun st' σ'' h1 h2 h3 h4 h5 h6 ↦ cont st' σ'' ⟨⟨h2, ?_, hM.same.trans (h4.sub fun x hx ↦ List.mem_cons_of_mem _ (hsub x hx)), hsub⟩,
      hM.state.trans (h4.sub fun b hb ↦ List.mem_singleton.mp hb ▸ List.mem_cons_self)⟩ h1 h5 h6
  have := hM.frame.trans h3
  rwa [List.append_nil] at this

/-- **A call of `memcpy`** of the whole held block `c` from bytes `o` on of the held block `b`. -/
theorem copy_mid (hmc : MemcpySpec rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hSr : Sr + (recFrame + 8) ≤ S) {b c : BitVec 64 × Nat} {o : Nat}
    (hM : Way rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 (recFrame + 8) σ' lines own L st.data) (hc : c ∈ own) (hn : c ∉ own1) (hb : b ∈ own) (hne : b ≠ c) (ho : o + c.2 ≤ b.2)
    (hpc : st.pc = Kraken.label! "memcpy") (hr : Reaches s0 st) (hdi : reg st.data .rdi = c.1) (hsi : reg st.data .rsi = off b.1 o) (hdx : (reg st.data .rdx).toNat = c.2)
    (cont : ∀ st', Way rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st'.data → st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hk := hM.kept
  have h1 := H.rsp
  have l1 := hk.la.2.2 _ (hk.own.live _ hc)
  obtain ⟨q1, q2, q3, -⟩ := part H hk hb ho
  have hoff : ∀ x ∈ own, x ≠ c → ∀ q, InRange x.1 x.2 q → ¬ InRange c.1 c.2 q := fun x hx hxc q h3 h4 ↦ hxc (live_eq hk.la (hk.own.live _ hx) (hk.own.live _ hc) h3 h4)
  have hW : ∀ x, InRange c.1 c.2 x → Mine S ps own m0 x := fun x hx ↦ .inr (.inr ⟨_, hc, hx⟩)
  obtain ⟨p1, p2, p3, -⟩ := plain_pre H hk (by decide) (by decide) hSr (W := InRange c.1 c.2) hW
  have hrs : (rspOf st.data).toNat = (rspOf m0).toNat - (recFrame + 8) := by rw [hk.rsp, H.sub (by omega)]
  refine lib_step hmc hpc ⟨⟨ProverAsm.Runtime.StackOk.down p1 (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩, p1, ?_⟩ hr fun st' hpc' hsp hq _ hr' ↦ ?_
  · rw [hdi, hdx]; exact l1.1
  · rw [hsi, hdx]; exact q1
  · rw [hdi, hdx]; exact l1.2.1
  · rw [hsi, hdx]; exact q2
  · rw [hdi, hsi, hdx]
    exact Fragment.apart_of_disjoint l1.2.2.2.2.1 l1.2.2.2.2.1 l1.2.1 q2 fun x hx hx' ↦ hoff b hb hne x (q3 x hx') hx
  · rw [hdi, hdx]
    have hw8 : NoWrap (rspOf st.data) 8 := by unfold NoWrap; omega
    refine Fragment.apart_of_disjoint l1.2.2.2.2.1 (by decide) l1.2.1 hw8 fun x hx hx' ↦ hk.own_stk H hc hx (H.stkR.mpr ?_)
    have := (inRange_iff hw8).mp hx'
    omega
  · have e : CopyMem Sr st.data = fun x ↦ scratchRet st.data Sr x ∨ InRange c.1 c.2 x := by
      funext x
      unfold CopyMem
      rw [hdi, hdx, or_comm]
    rw [e]
    exact p3
  obtain ⟨⟨⟨d, hq, hds⟩, hkept⟩, hdf⟩ := hq
  obtain ⟨-, -, hso, hsv⟩ := hq
  rw [hdi, hdx] at hso
  have hx := hM.toMid.wrote H hAr hSr hsp hdf hkept (W := InRange c.1 c.2) (L' := []) (fun q hq ↦ ?_) hW (fun o' ho' hw ↦ ?_) fun x hx q hq hw ↦ hoff x (hM.sub x hx) (fun he ↦ hn (he ▸ hx)) q hq hw
  · rw [List.append_nil] at hx
    refine cont st' ⟨hx, hM.state.trans fun b hb q hq ↦ ?_⟩ hpc' hsv.1 hr'
    obtain rfl := List.mem_singleton.mp hb
    have hs : ¬ scratch st.data Sr q := fun hs ↦ H.stk_blocks (H.stkR.mpr (by have := (hk.callee_stk H hSr).mp hs; omega)) ⟨_, List.mem_cons_self, hq⟩
    exact (hds q hs).trans (hso q fun h ↦ hk.own_ps H hc h hq)
  · exact (hds q fun h ↦ hq (.inr h)).trans (hso q fun h ↦ hq (.inl h))
  · have hs := slot_cases H hAr (F := recFrame) (by omega) ho'
    exact ((hk.own_src hc hw).elim hs.1.1 fun ⟨r, hr, hi⟩ ↦ hs.1.2.2 ⟨r, List.mem_cons_of_mem _ hr, hi⟩).elim

end

#guard_axioms alloc_mid
#guard_axioms free_mid
#guard_axioms copy_mid

end

end ProverAsm.Whir.Rec.Weights
