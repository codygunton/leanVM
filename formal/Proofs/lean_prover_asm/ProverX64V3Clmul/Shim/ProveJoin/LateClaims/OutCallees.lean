module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.OutCuts
public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Calls
public import ProverAsm.Verifier.X64.WeightsOf.Contract
import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Callees
import ProverX64V3Clmul.Runtime.AllocAbortOf
import ProverAsm.Bus.X64.LayoutTables.Heap
import ProverAsm.Bus.X64.LayoutTables.Pair.Frame
import ProverAsm.Bus.X64.Balance.Decompose.Need
import ProverAsm.Runtime.Fragment
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# `__rust_alloc` and `weights_of`, called by the body

- `rust_alloc_step`: RAX is null, or a new held block.
- `weights_step`: the weights of the bits, in a new held block whose `Vec` is at the word 480 of the frame, or a refused allocation.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Verifier.X64 (WeightsSpec WeightsPost WindowFnSpec WindowTableAt WindowsFit weightsTables weightsAligned weightsOfLabel)
open ProverAsm.Model.KeccakGkr.Stage (weightsOf)
open LeanVM.Parameters LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 4000

public section

section
variable [Host] {rt : Runtime} {S Sr Sf : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {s0 st : MachineState} {R : MachineState → Prop} {n : Nat}

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **`__rust_alloc(n, 8)`**: RAX is null and nothing changed, or a new held block. -/
theorem rust_alloc_step (hal : RustAllocSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! rustAllocLabel)
    (hdi : (reg st.data .rdi).toNat = n) (hsi : reg st.data .rsi = 8) (h0 : 0 < n) (hr : Reaches s0 st)
    (cont : ∀ st' σ'' own', (reg st'.data .rax = 0 ∧ own' = own ∨ reg st'.data .rax ≠ 0 ∧ (reg st'.data .rax).toNat % 8 = 0 ∧ own' = (reg st'.data .rax, n) :: own) →
      KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' own' st'.data → BusTables.After m0 rw s0 st rustAllocLabel [] own st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine rt_step H (hal σ') hSr h hpc (fun h1 h2 ↦ ⟨h1, by omega, ⟨3, by rw [hsi]; rfl⟩, h2⟩) hr fun m' ⟨⟨σ'', hp, hc, hh⟩, hdf⟩ ↦ ?_
  rw [hdi, hsi] at hc
  have hf : own.filter (· ∉ ([] : List (BitVec 64 × Nat))) = own := List.filter_eq_self.mpr fun _ _ ↦ by simp
  rcases hc with ⟨hx, hlv⟩ | ⟨hx, hha, hal, hlv⟩
  · refine ⟨σ'', fun _ ↦ False, fun _ ↦ False, [], [], own, [], hp, hh, hdf, fun b ↦ by rw [hlv]; simp, fun _ hb ↦ absurd hb List.not_mem_nil, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim,
      fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩, own_nodup h, fun st' e hk ha ↦ ?_⟩
    subst e
    exact cont st' σ'' own (.inl ⟨hx, rfl⟩) hk (hf ▸ ha)
  · refine ⟨σ'', fun _ ↦ False, fun _ ↦ False, [], [(reg m' .rax, n)], (reg m' .rax, n) :: own, [], hp, hh, hdf, fun b ↦ by rw [hlv]; simp [or_comm], fun _ hb ↦ absurd hb List.not_mem_nil, fun _ hx ↦ hx.elim,
      fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun b hb q hq ↦ ?_, fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ .inr (List.mem_singleton.mpr e)) fun hb ↦ .inl ⟨hb, List.not_mem_nil⟩,
      cons_nodup hp.2.2.1 hlv (fun c hc ↦ h.own.live c hc) (own_nodup h), fun st' e hk ha ↦ ?_⟩
    · obtain rfl := List.mem_singleton.mp hb
      have := (hha.2.2 _ hq).1
      rw [eq_add_off] at this
      exact this.imp_right fun hx ↦ .inl (hx.resolve_right id)
    · subst e
      exact cont st' σ'' _ (.inr ⟨hx, hal, rfl⟩) hk (hf ▸ ha)

/-- **`weights_of(out, f, words, len)`**: the words' weights in the held block `b`, the function's windows in a table of the file at `Ta`. -/
theorem weights_step (hsp : WeightsSpec rt Sr Sf) (hSr : Sr + 2888 + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! weightsOfLabel) (hs : Reaches s0 st)
    (stop : ∀ st', Reaches st st' → Runtime.AllocAbort st' → R st') {Ta : BitVec 64} {f : Label} {wins : Nat → List Window} {N len : Nat} (hf : WindowFnSpec Sf Ta wins N f) (hN : 0 < N)
    (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 ((Ta, 72 * N) :: ProverAsm.Statement.tableRegions weightsTables)) (hG : ∀ r ∈ (Ta, 72 * N) :: ProverAsm.Statement.tableRegions weightsTables, 0 < r.2 ∧ GotApart r.1 r.2)
    (hT : ProverAsm.Statement.TablesAt m0 S weightsTables) (hA : ∀ t ∈ weightsAligned, (addrOf t.1).toNat % t.2 = 0) (hW : ∀ d : DataMem, (∀ q, InRange Ta (72 * N) q → d.get? q = m0.dmem.get? q) → WindowTableAt d Ta wins N)
    {words : List E} {b : BitVec 64 × Nat} (hb : b ∈ own) (hwl : words.length = N) (hz : 24 * N ≤ b.2) (hwd : EsAt st.data.dmem b.1 words) (hfit : WindowsFit wins words.length len) (hlen : len % 8 = 0 ∧ 16 ≤ len ∧ len < 2 ^ 32)
    (r1 : reg st.data .rdi = fr m0 480) (r2 : reg st.data .rsi = addrOf f) (r3 : reg st.data .rdx = b.1) (r4 : reg st.data .rcx = BitVec.ofNat 64 N) (r5 : reg st.data .r8 = BitVec.ofNat 64 len)
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (p : BitVec 64), KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' ((p, 24 * len) :: own) st'.data → BusTables.After m0 rw s0 st weightsOfLabel [(480, 504)] own st' →
      ProverAsm.Runtime.WordAt st'.data.dmem (fr m0 480) 8 len → ProverAsm.Runtime.WordAt st'.data.dmem (fr m0 488) 8 p.toNat → ProverAsm.Runtime.WordAt st'.data.dmem (fr m0 496) 8 len → EsAt st'.data.dmem p (weightsOf wins words len).toList → p ≠ 0 → p.toNat % 8 = 0 →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨-, wb, -, -, -, -⟩ := own_live h hb
  have hin : ∀ q, InRange b.1 (24 * N) q → InRange b.1 b.2 q := fun q hq ↦ Nat.lt_of_lt_of_le hq hz
  have ro : RegionsRo σ' st.data Sr [(fr m0 480, 24)] ((b.1, 24 * N) :: ((Ta, 72 * N) :: ProverAsm.Statement.tableRegions weightsTables)) := regions_ro H hSr h Ro hG (by omega) (by omega) (L := [(b.1, 24 * N)]) fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact reads_own H h (by omega) (by omega) hb (show 0 < 24 * N by omega) (show NoWrap b.1 (24 * N) by unfold NoWrap at wb ⊢; omega) hin
  obtain ⟨wr, hrng⟩ := frame_range H (o := 480) (n := 24) (by omega) (by omega)
  have frx : ∀ q, InRange (fr m0 480) 24 q → scratchRet m0 S q := fun q hq ↦ by obtain ⟨o, ho, rfl, -⟩ := hrng q hq; exact H.xslot_stk (by omega)
  have now := fun q (hq : InRange Ta (72 * N) q) ↦ Ro.now H h (q := q) ⟨_, List.mem_cons_self, hq⟩
  refine callee_step H (Q := WeightsPost rt Sr σ' wins words len st.data) (E := Runtime.AllocAbort) hSr h hpc (fun hp hc ↦ ?_) hs (fun st' hr' he ↦ .done _ (stop st' hr' he)) fun m' hq ↦ ?_
  · have := hsp σ' Ta f wins N words len hf st.data ⟨hp, hc, fun i hi ↦ ?_, r2, by rw [r3]; exact hwd, ⟨by rw [r4, hwl], by omega, by omega⟩, ⟨r5, hlen⟩, ⟨hW _ fun q hq ↦ (now q hq).1, fun i hi ↦ ?_⟩, hfit,
      (Ro.sub (ts' := ProverAsm.Statement.tableRegions weightsTables) fun _ h ↦ List.mem_cons_of_mem _ h).tablesAt H h (by omega) (by omega) hT, hA, by rw [r1, r3, hwl]; exact ro⟩
    · rw [← hpc] at this
      exact this.mono fun _ h ↦ h.imp_right fun h ↦ Runtime.AllocAbort.of_stop h.2
    · rw [r1]
      exact h.stk_map H (frx _ (inRange_lt' hi))
    · exact (now _ (inRange_lt' hi)).2.1
  · obtain ⟨σ'', p, hp, hgift, hh, hdf, ⟨hv, hes⟩, hu, hlv, hfr⟩ := hq
    rw [r1] at hp hv hu
    have hl : (weightsOf wins words len).toList.length = len := by rw [Array.length_toList]; exact ProverAsm.Verifier.X64.accW_size
    rw [hl] at hv
    refine ⟨σ'', _, _, fun _ ↦ False, [], [(p, 24 * len)], (p, 24 * len) :: own, own, [(480, 504)], hp, hh, hdf, fun b ↦ ?_, fun _ hb ↦ absurd hb List.not_mem_nil,
      fun b hb ↦ ⟨hb, List.not_mem_nil⟩, fun q hq ↦ .inr (.inl ?_), fun q hq hx ↦ ?_, fun _ hx ↦ hx.elim, fun b hb q hq ↦ ?_, fun b hb ↦ (List.mem_cons.mp hb).symm.imp (fun hb ↦ ⟨hb, List.not_mem_nil⟩) fun e ↦ List.mem_singleton.mpr e,
      cons_nodup hp.2.2.1 hlv (fun c hc ↦ h.own.live c hc) (own_nodup h), fun st' e hk ha _ ↦ ?_⟩
    · rw [hlv]
      simp only [List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, or_false]
      exact or_comm
    · obtain ⟨o, ho, e, h1, h2⟩ := hrng q hq
      exact ⟨o, ho, e, _, List.mem_singleton.mpr rfl, h1, h2⟩
    · have hst := frx q hq
      exact ((hgift q hx).elim (fun hx ↦ h.stk_rt H hst (.inl hx)) fun hx ↦ ProverAsm.Runtime.not_none_of_some (h.stk_map H hst) hx).elim
    · obtain rfl := List.mem_singleton.mp hb
      have := (hfr.1.2.2 _ hq).1
      rw [eq_add_off] at this
      exact this.imp_right fun hx ↦ .inl (hx.resolve_right id)
    · subst e
      obtain ⟨c1, a1, a2, a3, -, -, a4, a5⟩ := hv
      have at' : ∀ o, off (fr m0 480) o = fr m0 (480 + o) := fun o ↦ (fr_add m0 480 o).symm
      rw [at'] at a2 a3
      exact cont st' σ'' p hk ha (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hu) (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt a2) (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt a3) hes a4 a5

end

#guard_axioms rust_alloc_step
#guard_axioms weights_step

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
