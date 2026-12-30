module

public import ProverAsm.Contract.Prove.HoldStarted
import ProverX64V3Clmul.Shim.ProgramNew.Valid.Facts
import ProverAsm.Heavy

/-!
# From `start`'s return in Prove to the call of `cpu::prove` (x86-64)

`prove_to_cpu_prove_blocks` gives the call of `cpu::prove` from Prove's entry. So it does not say that the call comes after `start`'s return, which `entry_started` gives from the same entry.
Here its proof is cut at that return:

- `StartReturned`: the state at `start`'s return: what `entry_started` says of it, with `start`'s postcondition;
- **`started_to_cpu_prove`**: from such a state the run reaches `cpu::prove`'s call, or Prove's return (`ReturnK`).

The proof is the second part of `prove_to_cpu_prove_blocks`'s, word for word. That theorem can be `entry_started`, then this one.
-/

namespace ProverAsm.Contract.Prove

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverX64V3Clmul.Shim
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverX64V3Clmul.Shim.StartK (StartSpecK StartPreK StartPostK StartLeaves startWrites startBlocks keysCell)
open EntryImage

/-- **At `start`'s return** in the run of Prove from its entry `b`: the cut after the call, with what `start` left since the call's state `m1` (`QLeaves`: `StartPost` for the
representation `PR`, and what `start` wrote). -/
@[expose] public def StartReturned [Host] (PR : ProgramRepr) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (x : Input) (st : MachineState) : Prop :=
  ∃ g m1, AtStart b m1 ∧ KeptRel (rtRel b.σ₀.own) b.m0.dmem m1.dmem ∧ At2 b.k b.m0 frameSize (outK b tb) NoH started (QLeaves PR b tb x m1) g st (rtRel b.σ₀.own)

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off : Nat}

/-- **From `start`'s return to `cpu::prove`'s call**, in a representation `PR'` that the return selects (`hsw`, as in `prove_to_cpu_prove_blocks`). -/
theorem started_to_cpu_prove {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
    {cell : BitVec 64} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} (he : EntryHyp b x R)
    {X : BitVec 64 → Prop} (hX : ExtraAt X tb b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hh : HoleUnmapped b.m0.dmem)
    (hr : ReadyCall b.σ₀ tb cell off M t b.m0.dmem) (hs : MemSafe proveImageAll b.σ₀ M)
    (hm : ∀ p, M p → (b.m0.dmem.get? p).isSome)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) (hR : ∀ p, R p → ¬ InHole p)
    (hcall : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hkeys : ∀ p, M p → ¬ InRange (keysCell tb) 24 p) (hRm : ∀ p, R p → (b.m0.dmem.get? p).isSome)
    {G : ProgramRepr → List HeapBlock → Prop}
    (hsw : ∀ σ1 m1 σ' d, StartPost PR x b.outp b.res σ1 m1 σ' d → LiveApart σ' d → ∃ PR', ProgramDropSpec PR' b.rt b.S ∧ G PR' σ'.live ∧
      ∀ σ2 m2, StartPost PR x b.outp b.res σ2 m2 σ' d → StartPost PR' x b.outp b.res σ2 m2 σ' d)
    (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8)) (hfree : FreeSpec b.rt b.S)
    {st : MachineState} (hst : StartReturned PR b tb x st) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Kraken.label! cpuProveLabel ∧
      ∃ PR' σ program bl, G PR' σ.live ∧ StartProgram x program ∧ CpuProvePreGot PR' b.rt b.S σ x program bl x.rho st.data ∧
        SharedCall PR' tb cell off b.σ₀ b.m0 (sharedMem tb (withTables M st.data.dmem) t) b.S σ program bl st.data ∧
        ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧ OffFrame b σ.live ∧
        AtSlots b st.data ∧ ProgramApart bl st.data ∧ ExtraKept X b.m0.dmem b.S σ st.data ∧
        EntryBlocks b (sharedMem tb M t) (sharedMem tb (withTables M st.data.dmem) t) σ st.data) ∨ ReturnK C b tb x st)
      st := by
  have he' := he.toEntryBase
  have hla := he.rt.2.2.1
  obtain ⟨g, m1, hat, hk1, hA⟩ := hst
  obtain ⟨q1, q2, q3, σ', hpost, hsp, hlv⟩ := hA.p
  obtain ⟨PR', hdrop, hG, hin⟩ := hsw _ _ _ _ hsp hpost.1.2.2.1
  have hA : At2 b.k b.m0 frameSize (outK b tb) NoH started (QLeaves PR' b tb x m1) g st (rtRel b.σ₀.own) :=
    { hA with p := ⟨q1, q2, q3, σ', hpost, hin _ _ hsp, hlv⟩ }
  obtain ⟨L, d, ZR⟩ := restarted he' himg hh hr hs hm hcw hcall hkeys hRm hla hat hk1 hpost (hin _ _ hsp) hlv
  obtain ⟨Z, hsp', S, hT56, he1, himg1, hr1, hs1, hm1, hcall1, hh1, -⟩ := id ZR
  -- the walk from the restarted entry
  have hV := readyVocab_entry himg1 hr1 hs1 hm1 S.apart he1.got hcw
  have K0 : HoldEntry (b.restart d (σ'.without L)) _ R := sharedHold_entry himg1 hV hh1 he1 S.apart hR hcall1
  obtain ⟨hX1, hXs⟩ := hX.restart S
  have hX1 : ExtraAt X tb (b.restart d (σ'.without L)).σ₀ (frameSize + (b.restart d (σ'.without L)).S) 1 R (b.restart d (σ'.without L)).buf (b.restart d (σ'.without L)).cap
      (b.restart d (σ'.without L)).m0 := hX1
  have K := hX1.entry he1 hh1 K0
  have hoff : OffFrame b σ'.live := fun c hc q hq hs' ↦ by
    by_cases hc0 : c ∈ b.σ₀.live
    · exact Fragment.not_apart (hla.2.2 c hc0).2.1 (he.noWrap _ objs_stack) hq hs' (hstk c hc0)
    · have h := obj_byte he' (.inl hs')
      exact (Z.new_byte hc hc0 hq).elim h.2 fun hn ↦ none_some hn h.1
  have hcut := Z.cut (Q := fun l ↦ OffFrame b l ∧ G PR' l ∧ ∀ c ∈ b.σ₀.live, c ∈ l) he' himg hla hh hA hsp' K ⟨hoff, hG, hlv.1⟩
  refine (started_held (C := C) (PR := PR') rfl ⟨he1, K, hp, hfree, hdrop⟩
    (at_watch hcut rfl hcut.p.hole (hcut.p.watch K))).mono fun st' h ↦ ?_
  rcases h with ⟨⟨hpc, -, σ, program, bl, h1, h2, ⟨hoff', hG', hlk⟩, hsl, hpa, hcs⟩, h0⟩ | h
  swap
  · exact .inr (Z.final he' hla h)
  obtain ⟨h2, hXk⟩ := hX1.call hh1 K0 h2
  have hSC := sharedCall_of_held himg1 hV hh1 (fun q hq ↦ shared_fixed himg1 hs1 hr1.table hq) h2
    fun _ hq ↦ Ctx.OffStack.call he' hoff' hsl.rsp hsl.res hsl.prog hsl.pub hq
  -- `TABLES` at the call
  have hTs : ∀ i < 56, st'.data.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi ↦
    h2.2.1.same _ (.inr (.inr (.inl (.inl (.inr (written_stat (tables_written hi)))))))
  have hw0 := (hlv.2.2.2.1 h0).1
  have ht : ThreadsStep b.σ₀ (σ'.without L) b.m0 { b.m0 with dmem := d } := by
    refine ⟨congrFun S.threads.1 0, fun hu ↦ ⟨S.threads, fun hu' ↦ hu ?_⟩⟩
    refine ProverAsm.Runtime.WordAt.of_agree hu' fun i hi ↦ ?_
    have hx : InRange (addrOf poolLabel) 16 (addrOf poolLabel + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) := by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact inRange_offset (by omega)
    obtain ⟨⟨h1, h2, -⟩, -⟩ := writable_facts himg (stat_image
      (stat_ready (l := (poolLabel, 16)) (by decide +kernel) hx))
    exact (S.same _ h1 h2 (off_written himg (a := .static (poolLabel, 16)) (by decide +kernel)
      (by decide +kernel) hx)).symm
  have hM' : withTables M st'.data.dmem = withTables M d := by
    funext q
    unfold withTables
    rw [gPowBlocks_same hTs]
  refine .inl ⟨hpc, PR', σ, program, bl, hG', h1, h2.1, ?_, ?_, hoff', ⟨hsl.ret, hsl.rsp, hsl.res, hsl.prog, hsl.pub⟩, hpa,
    { hXk with same := fun q hq ↦ (hXk.same q hq).trans (hXs q hq) }, ZR.entryBlocks he himg hstk hlk hcs hM'⟩
  · rw [hM']
    exact { hSC with shared := ⟨ready_since hSC.shared.1 ht, hSC.shared.2⟩ }
  · refine hw0.of_agree fun i hi ↦ ?_
    have e : addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i = addrOf gPowTablesLabel + BitVec.ofNat 64 (48 + i) :=
      by
      rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
    show st'.data.dmem.get? (addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i)
    rw [e]
    exact (hTs _ (by omega)).trans (hT56 _ (by omega))

end

#guard_axioms started_to_cpu_prove

end ProverAsm.Contract.Prove
