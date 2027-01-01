module

public import ProverAsm.Contract.Prove.HoldReturn
import ProverAsm.Heavy

/-!
# From `start`'s return to `cpu::prove`'s call, or to a return that keeps the process (x86-64)

`started_to_call` has all that is known at `cpu::prove`'s call, and of a return with an error only what the caller of one call needs (`ReturnK`). `prove_to_return` has the return's state too (`ReturnKept`),
but less of the call. **`started_to_ends`** has both, from one state.
-/

namespace ProverAsm.Contract.Prove

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverX64V3Clmul.Shim
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverX64V3Clmul.Shim.StartK (StartSpecK StartLeaves startWrites startBlocks keysCell)
open EntryImage

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off : Nat}

/-- **From `start`'s return to `cpu::prove`'s call, or to Prove's return with an error of the input**: each with all that is known there. `PR'`: the representation that the return selects (`hsw`), with the
program's drop in each runtime that has a contract of `free`. -/
theorem started_to_ends {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
    {cell : BitVec 64} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} (he : EntryHyp b x R)
    {X : BitVec 64 → Prop} (hX : ExtraAt X tb b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hh : HoleUnmapped b.m0.dmem)
    (hr : ReadyCall b.σ₀ tb cell off M t b.m0.dmem) (hs : MemSafe proveImageAll b.σ₀ M)
    (hm : ∀ p, M p → (b.m0.dmem.get? p).isSome)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) (hR : ∀ p, R p → ¬ InHole p)
    (hcall : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hkeys : ∀ p, M p → ¬ InRange (keysCell tb) 24 p) (hRm : ∀ p, R p → (b.m0.dmem.get? p).isSome)
    {G : ProgramRepr → List HeapBlock → Prop} {Sf : Nat}
    (hsw : ∀ σ1 m1 σ' d, StartPost PR x b.outp b.res σ1 m1 σ' d → LiveApart σ' d → ∃ PR', (∀ rt, FreeSpec rt Sf → ProgramDropSpec PR' rt b.S) ∧ G PR' σ'.live ∧
      ∀ σ2 m2, StartPost PR x b.outp b.res σ2 m2 σ' d → StartPost PR' x b.outp b.res σ2 m2 σ' d)
    (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8)) (hfree : FreeSpec b.rt b.S) (hfree' : FreeSpec b.rt Sf)
    {st : MachineState} (hst : StartReturned PR b tb x st) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Kraken.label! cpuProveLabel ∧
      ∃ PR' σ program bl, G PR' σ.live ∧ StartProgram x program ∧ CpuProvePreGot PR' b.rt b.S σ x program bl x.rho st.data ∧
        SharedCall PR' tb cell off b.σ₀ b.m0 (sharedMem tb (withTables M st.data.dmem) t) b.S σ program bl st.data ∧
        ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧ OffFrame b σ.live ∧
        AtSlots b st.data ∧ ProgramApart bl st.data ∧ ExtraKept X b.m0.dmem b.S σ st.data ∧
        EntryBlocks b (sharedMem tb M t) (sharedMem tb (withTables M st.data.dmem) t) σ st.data ∧ CallRestart PR' b tb cell off x R M t σ program bl st ∧ b.SameBuf b.m0 st.data) ∨ (ReturnK C b tb x st ∧ ∃ σ t', ReturnKept b tb cell off R M X t' σ st.data))
      st := by
  have he' := he.toEntryBase
  have hla := he.rt.2.2.1
  obtain ⟨g, m1, hat, hk1, hA⟩ := hst
  obtain ⟨q1, q2, q3, σ', hpost, hsp, hlv⟩ := hA.p
  obtain ⟨PR', hdrop, hG, hin⟩ := hsw _ _ _ _ hsp hpost.1.2.2.1
  have hA : At2 b.k b.m0 frameSize (outK b tb) NoH started (QLeaves PR' b tb x m1) g st (rtRel b.σ₀.own) :=
    { hA with p := ⟨q1, q2, q3, σ', hpost, hin _ _ hsp, hlv⟩ }
  obtain ⟨L, d, Z⟩ := restarted he' himg hh hr hs hm hcw hcall hkeys hRm hla hat hk1 hpost (hin _ _ hsp) hlv
  have hV := readyVocab_entry Z.image Z.ready Z.safe Z.mapped Z.step.apart Z.base.got hcw
  have K0 : HoldEntry (b.restart d (σ'.without L)) _ R := sharedHold_entry Z.image hV Z.hole Z.base Z.step.apart hR Z.apart
  have hX1 : ExtraAt X tb (b.restart d (σ'.without L)).σ₀ (frameSize + (b.restart d (σ'.without L)).S) 1 R (b.restart d (σ'.without L)).buf (b.restart d (σ'.without L)).cap
      (b.restart d (σ'.without L)).m0 := (hX.restart Z.step).1
  have K := hX1.entry Z.base Z.hole K0
  have hoff : OffFrame b σ'.live := fun c hc q hq hs' ↦ by
    by_cases hc0 : c ∈ b.σ₀.live
    · exact Fragment.not_apart (hla.2.2 c hc0).2.1 (he.noWrap _ objs_stack) hq hs' (hstk c hc0)
    · have h := obj_byte he' (.inl hs')
      exact (Z.at_.new_byte hc hc0 hq).elim h.2 fun hn ↦ none_some hn h.1
  have hcut := Z.at_.cut (Q := fun l ↦ OffFrame b l ∧ (G PR' l ∧ (∀ c ∈ (σ'.without L).live, c ∈ l) ∧ ∀ c ∈ l, c ∈ (σ'.without L).live ∨ c ∈ L) ∧ (∀ c ∈ b.σ₀.live, c ∈ l) ∧
      NewOrOld (b.restart d (σ'.without L)) l) he' himg hla hh hA Z.post K
    ⟨hoff, ⟨hG, fun _ hc ↦ (mem_without.mp hc).1, fun c hc ↦ (Classical.em (c ∈ L)).symm.imp_left fun hL ↦ mem_without.mpr ⟨hc, hL⟩⟩, hlv.1,
      fun c hc ↦ (Classical.em (c ∈ L)).symm.imp (fun hL ↦ mem_without.mpr ⟨hc, hL⟩) fun hL _ hi ↦ .inr (Z.at_.gone' he' ⟨c, hL, inRange_offset hi⟩)⟩
  -- a held block is off the input's areas and the jump tables
  have hL : ∀ q, InRegions (sharedHold (σ'.without L) (sharedMem tb (withTables M d) t) d).L q → ¬ R q ∧ ¬ InRange b.jt 20 q ∧ ¬ InRange b.hjt 64 q := fun q ⟨c, hc, hx⟩ ↦ by
    obtain ⟨hc, hm⟩ := mem_shared.mp hc
    have ro : ∀ r ∈ proveImageAll.fixed, ¬ InRange r.1 r.2 q := fun r hr hy ↦ ((Z.image.held.held r (List.mem_append_left _ hr)).2 q hy).2.1 c hc hx
    refine ⟨fun hq ↦ Z.apart q (.inr ⟨c, hc, hm, hx⟩) (.inl hq), ?_, ro _ (startRo_fixed (b.hjt, 64) (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))⟩
    obtain ⟨j, hj, e⟩ := List.mem_map.mp entry_jump
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have h := ro _ (jump_fixed hj)
    rw [e1, e2] at h
    exact h
  refine (started_return (C := C) rfl Z.base K hp hL Z.step.apart (fun _ h ↦ ⟨h.2.1.2.1, h.2.2.2⟩) hfree (hdrop _ (FreeSpec.hide hfree'))
    (at_watch hcut rfl hcut.p.hole (hcut.p.watch K))).mono fun st' h ↦ ?_
  rcases h with ⟨⟨h, hsb⟩, h0⟩ | ⟨hF, σ, hn, hH, hb, hnew⟩
  · obtain ⟨hpc, σ, program, bl, h1, h2⟩ := Z.called (G := fun l ↦ G PR' l ∧ (∀ c ∈ (σ'.without L).live, c ∈ l) ∧ ∀ c ∈ l, c ∈ (σ'.without L).live ∨ c ∈ L) he hX himg hcw hR hstk (hlv.2.2.2.1 h0).1 h
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h2
    exact .inl ⟨hpc, PR', σ, program, bl, h1.1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, fun q hq ↦ (hsb q hq).trans (Z.at_.buf_same he' himg q hq)⟩
  · obtain ⟨t', h⟩ := Z.kept hcw hX himg hn hH hb hnew
    exact .inr ⟨Z.at_.final he' hla hF, σ, t', h⟩

end

#guard_axioms started_to_ends

end ProverAsm.Contract.Prove
