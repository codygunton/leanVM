module

public import ProverAsm.Whir.Rec.Kit.Heap
import ProverAsm.Heavy

/-!
# A call of `__rust_realloc` in the recursive prover's body

`realloc_step`: the call with the held block `(p, n0)` for `n` bytes: refused, and all blocks as they were, or a new held block in its place with the first bytes of the old one.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)

set_option linter.unusedSectionVars false

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {F n n0 : Nat} {p : BitVec 64} {s0 st : MachineState} {R : MachineState → Prop}

/-- **A call of `__rust_realloc`.** -/
theorem realloc_step (hre : RustReallocSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 8)
    (hk : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines ((p, n0) :: own) st.data) (hS : 48 ≤ F) (h16 : (F + 8) % 16 = 0) (hn : Sr + (F + 8) ≤ S) (hpc : st.pc = Kraken.label! rustReallocLabel)
    (hr : Reaches s0 st) (hdi : reg st.data .rdi = p) (hsi : (reg st.data .rsi).toNat = n0) (hdx : PowTwo (reg st.data .rdx).toNat) (hcx : (reg st.data .rcx).toNat = n) (h0 : 0 < n)
    (cont : ∀ st' σ'' q, st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 → reg st'.data .rax = q → FrSame m0 F (F + 8 + 8) [] st.data.dmem st'.data.dmem →
      OwnSame ((ps, proverStateBytes) :: own) st.data.dmem st'.data.dmem → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      ((q = 0 ∧ Host.refuses ∧ CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ'' lines ((p, n0) :: own) st'.data) ∨
        (q ≠ 0 ∧ BytesAt st'.data.dmem q (bytesOf st.data.dmem p (min n0 n)) ∧ CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ'' lines ((q, n) :: own) st'.data)) → Reaches st st' → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hlk := hk.la
  have hmem : (p, n0) ∈ (p, n0) :: own := List.mem_cons_self
  have hl := hlk.2.2 _ (hk.own.live _ hmem)
  have hnd := own_nodup hk.own hlk
  have hpn : (p, n0) ∉ own := (List.nodup_cons.mp hnd).1
  refine lib_step (hre σ') hpc ⟨hk.rtPre H (by omega) hn, by rw [hdi, hsi]; exact hk.own.live _ hmem, by rw [hdi, hsi]; exact hl.1, by rw [hdi, hsi]; exact hl.2.1, fun i hi hx ↦ ?_, by omega, hdx, hk.rule H h16 (by omega)⟩ hr
    fun st' h1 h2 ⟨⟨σ'', hx, _⟩, hdf⟩ hr1 hr2 ↦ ?_
  · rw [hdi] at hx
    exact hk.own_stk H hmem (inRange_lt' (hsi ▸ hi)) (stk_ret H (hk.callee_ret H (by omega) hn hx))
  have hsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 F := by
    rw [h2, hk.rsp, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 F = x
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl]
    bv_omega
  rw [hdi, hsi, hcx] at hx
  rcases hx with ⟨hq, hR, hlive, why⟩ | ⟨hq, hR, hh, -, hb, hlive⟩
  · refine cont st' σ'' _ h1 h2 rfl (frSame_rt H hA hk hn hR fun _ _ hw ↦ hw.elim)
      ((ownSame_cons (ps_same_rt H hk hS hn hR fun _ _ hw ↦ hw) (ownSame_rt H hk (by omega) hn hR (fun _ h ↦ h) fun _ _ _ _ hw ↦ hw)).sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) hR.1.1 (.inl ⟨hq, why, ?_⟩) hr1 hr2
    exact hk.rtCall (old := []) (new := []) H (by omega) hn hR hsp hdf (fun b ↦ by rw [hlive]; simp) (fun _ hb ↦ absurd hb List.not_mem_nil) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
      (fun _ hb ↦ absurd hb List.not_mem_nil) (fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩) hnd
  · have hoff : ∀ b ∈ own, ∀ q, InRange b.1 b.2 q → ¬ InRange p n0 q := fun b hb q h3 h4 ↦
      hpn (live_eq hlk (hk.own.live _ hmem) (hk.own.live _ (List.mem_cons_of_mem _ hb)) h4 h3 ▸ hb)
    have hsrc : ∀ x, InRange (reg st'.data .rax) n x → σ'.own x ∨ (st.data.dmem.get? x).isNone ∨ InRange p n0 x := fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
      exact (hh.2.2 i hi).1
    have hnew : (reg st'.data .rax, n) ∉ own := fun hb' ↦ by
      have hq' := inRange_self (a := reg st'.data .rax) (hlk.2.2 _ (hk.own.live _ (List.mem_cons_of_mem _ hb'))).2.2.2.2.1
      rcases hsrc _ hq' with h3 | h3 | h3
      · exact hk.own_rt (List.mem_cons_of_mem _ hb') hq' (.inl h3)
      · exact hk.own_rt (List.mem_cons_of_mem _ hb') hq' (.inr (.inl h3))
      · exact hoff _ hb' _ hq' h3
    refine cont st' σ'' _ h1 h2 rfl (frSame_rt H hA hk hn hR fun o ho hw ↦ ?_) (ownSame_cons (ps_same_rt H hk hS hn hR fun q hq hw ↦ hk.own_ps H hmem hw hq)
      (ownSame_rt H hk (by omega) hn hR (fun b hb' ↦ List.mem_cons_of_mem _ hb') hoff)) hR.1.1 (.inr ⟨hq, hb, ?_⟩) hr1 hr2
    · have hst := (slot_cases H hA (F := F) (by omega) ho).1
      exact ((hk.own_src hmem hw).elim hst.1 fun ⟨b, hb, h⟩ ↦ hst.2.2 ⟨b, List.mem_cons_of_mem _ hb, h⟩).elim
    · classical
      refine hk.rtCall (old := [(p, n0)]) (new := [(reg st'.data .rax, n)]) H (by omega) hn hR hsp hdf (fun b ↦ ?_) (fun b hb' ↦ .inl (List.mem_singleton.mp hb' ▸ hmem)) (fun q hq ↦ .inr (.inr ⟨_, hmem, hq⟩))
        (fun q hq _ ↦ ⟨_, List.mem_singleton_self _, hq⟩) (fun q hq ↦ ⟨_, List.mem_singleton_self _, hq⟩) (fun b hb' ↦ .inr fun q hq ↦ ?_)
        (fun b hb' ↦ (List.mem_cons.mp hb').elim (fun e ↦ .inr (e ▸ List.mem_singleton_self _)) fun hb' ↦ .inl ⟨List.mem_cons_of_mem _ hb', fun hx ↦ hpn (List.mem_singleton.mp hx ▸ hb')⟩)
        (List.nodup_cons.mpr ⟨hnew, (List.nodup_cons.mp hnd).2⟩)
      · rw [hlive]
        by_cases he : b = (p, n0)
        · subst he
          have hnl : σ'.live.Nodup := hlk.2.1.imp_of_mem fun {x y} hx _ hxy e ↦ by
            subst e
            have := (hlk.2.2 x hx).2.2.2.2.1
            unfold Apart at hxy
            omega
          have h3 := hnl.not_mem_erase (a := (p, n0))
          simpa using fun h ↦ absurd h h3
        · simp [he, List.mem_erase_of_ne he, or_comm]
      · obtain rfl := List.mem_singleton.mp hb'
        exact (hsrc q hq).imp_right fun h ↦ h.imp_right fun h ↦ ⟨_, List.mem_singleton_self _, h⟩

end

#guard_axioms realloc_step

end ProverAsm.Whir.Rec.Kit
