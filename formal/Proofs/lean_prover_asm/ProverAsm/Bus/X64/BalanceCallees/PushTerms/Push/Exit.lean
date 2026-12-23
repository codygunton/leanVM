module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push.Entry

/-!
# `leaf::push_terms`: the return from `done`, and the bytes it only reads

`done_step`: at `done` (145) with the terms and the constant `pushTerms pub w c (ts, k)` (`Acc`), the frame popped
and the return: `PushTermsPost`. The leaf writes nothing; the runtime's part is `RtIn` at `done`, the memory's the
cut's frame, its constant and the outer memory.

`keep_at`: at a cut that writes only the frame and the constant, a byte the function only reads, not the
constant's, is the entry's.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Coord pushTerms)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverX64V3Clmul.Bus.LeafPushTerms (jumpTargets)
open ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm (ww_of_exit inLim_pair inLim_lohi)
open ProverAsm.Bus.X64.Coarsen (df_leaf)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {SS : Nat} {σ0 : RtState} {c : Coord} {w : E} {pub : Nat}
  {ts : Array Term} {kc : E} {tp : BitVec 64} {cap : Nat} {inputs : BitVec 64 → Prop} {m0 : MachineData}

namespace Facts
variable (h : Facts rt SS σ0 c w pub ts kc tp cap inputs m0)
include h

/-- A byte of a cut's frame range or of its constant: the scratch stack or the constant. -/
theorem lim_cases (hS : 112 ≤ SS) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k m0 σ0 SS tp cap A P g st) (hrs0 : A.rs[0]? = some (17, 120)) {j : Nat}
    (hrsj : A.rs[j]? = some (Reg64.r8.idx, 24)) {a : BitVec 64}
    (ha : InLim (A.envAt k g st.data) [(0, 0, 112), (j, 0, 24)] a) :
    scratch m0 SS a ∨ InRange (reg m0 .r8) 24 a := by
  obtain ⟨-, -, ⟨⟨hnK, -⟩, -⟩, -⟩ := h.reg_parts
  rcases inLim_pair ha with ha | ha
  · exact .inl (inLim_scratch h.rt hS hA hrs0 (l := [(0, 0, 112)]) (by decide) ha)
  · have hb : (A.envAt k g st.data).regions[j]? = some (reg m0 .r8, 24) := by
      show (A.regions g)[j]? = _
      rw [Cut.regions_get, hrsj]
      show some (g Reg64.r8.idx, 24) = _
      rw [hA.fixed.regs .r8]
    have := inLim_lohi hb ha
    unfold NoWrap at hnK
    exact .inr ((inRange_iff hnK).mpr ⟨by omega, by omega⟩)

/-- **A byte the function only reads, not the constant's, is the entry's** at a cut that writes only the frame
and the constant. -/
theorem keep_at {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k m0 σ0 SS tp cap A P g st)
    (hd : ∀ a, InLim (A.envAt k g st.data) A.dirty a → scratch m0 SS a ∨ InRange (reg m0 .r8) 24 a)
    {a : BitVec 64} (hm : MineF σ0 SS m0 (Xv m0 tp cap) a) (hk : ¬InRange (reg m0 .r8) 24 a) :
    st.data.dmem.get? a = m0.dmem.get? a := by
  refine hA.frame a fun hf => ?_
  rcases hf with hf | hf | hf | hf
  · exact (hd a hf).elim (fun hs => hm.2.2.1 (scratch_ret hs)) hk
  · exact hf
  · exact hm.not_out h.rt hf
  · exact hm.not_unm hf

/-- **The return**: from `done`, with the terms and the constant `r`, `PushTermsPost`'s facts for `r`. -/
theorem done_step (hp : Placed pcode k) (hS : 112 ≤ SS) {r : Array Term × E} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k m0 σ0 SS tp cap done (fun _ d => Acc rt σ0 m0 tp cap r d) g st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      ∃ σ' tp' cap', RtPost rt SS σ0 σ' (fun p ↦ InRange (reg m0 .rcx) 24 p ∨ InRange (reg m0 .r8) 24 p ∨
          InRange tp (48 * cap) p) m0 st'.data ∧ st'.data.df = false ∧
        (∀ b ∈ σ0.live, b ≠ (tp, 48 * cap) → b ∈ σ'.live) ∧
        Statement.TranscriptTier.NotOwned σ' [(reg m0 .rcx, 24), (reg m0 .r8, 24)] ∧
        TermsAt st'.data.dmem (reg m0 .rcx) tp' r.1 ∧
        UsizeAt st'.data.dmem (reg m0 .rcx) cap' ∧ (cap' = 0 ∨ (tp', 48 * cap') ∈ σ'.live) ∧
        ((tp', cap') = (tp, cap) ∨ 0 < cap' ∧ Statement.Bus.X64.Owned SS σ0 σ' (InRange tp (48 * cap)) m0 st'.data
          tp' (48 * cap')) ∧
        BytesAt st'.data.dmem (reg m0 .r8) r.2.toBytes) st := by
  obtain ⟨hdf, σ, tp', cap', hσ, hB, hno, hK⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wDone ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc done_exit
  have hso : SameOutside st.data.dmem st'.data.dmem (fun _ => False) :=
    (hm.sameOutside_within hA.wf (ww_of_exit done_exit)).mono fun a ⟨q, hq, _⟩ => by cases hq
  have hk := hm.kept_ro hA.wf
  have hσ' : RtIn rt σ0 m0 (Xv m0 tp cap) σ st'.data :=
    hσ.frame hso hk (fun _ h => h.elim) fun _ _ _ _ h => h
  obtain ⟨hT, hU, hl, hsame, hsrc, hkeep⟩ := hB
  have hG : ∀ a, Xv m0 tp cap a →
      InRange (reg m0 .rcx) 24 a ∨ InRange (reg m0 .r8) 24 a ∨ InRange tp (48 * cap) a :=
    fun a ha => ha.elim .inl fun h => .inr (.inr h)
  refine .done _ ⟨e1, e2, σ, tp', cap', ⟨e3, hσ'.1, hσ'.2.1, fun a ha => e4 a fun hq => ha ?_, fun a ha => ?_,
    hσ'.2.2.1⟩, (df_leaf hm).trans hdf, fun b hb hne => (hkeep b hb hne).1, hno,
    TermsAt.move' hT (fun i _ => hso _ id) (fun i _ => hso _ id),
    ProverAsm.Bus.X64.UsizeAt.of_eq hU fun i _ => hso _ id, hl, ?_, fun i hi => (hso _ id).trans (hK i hi)⟩
  · rcases hq with hq | hq | hq | hq
    · rw [List.append_nil] at hq
      exact (h.lim_cases hS hA rfl (j := 1) rfl hq).elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inl (.inr (.inl h))))
    · exact hq.elim
    · rcases out_scratch h.rt hq with hq | hq | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl (hG a hq)))
    · exact .inr (.inr (.inr hq))
  · rcases hσ.2.2.2 a ha with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (hG a h1))
  · rcases hsame with ⟨rfl, rfl⟩ | hpos
    · exact .inl rfl
    rcases hl with h0 | hl'
    · omega
    obtain ⟨hnw, -, hno', -, hmap⟩ := live_facts hσ' hl'
    exact .inr ⟨hpos, .inr ⟨48 * cap', le_rfl, ⟨hmap, hnw, fun i hi => ⟨hsrc i hi, hno' i hi, h.src_off (hsrc i hi)⟩⟩,
      hl'⟩⟩

end Facts

end

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push
