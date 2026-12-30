module

public import ProverX64V3Clmul.Hints.ClaimTable
public import ProverX64V3Clmul.Runtime.Ghost.ClaimGo
import ProverAsm.Heavy

/-!
# A claim that may build `TABLE`: from its ghost run to its confined walk (x86-64)

`ClaimTable.go`: if from each first ghost state the claim's run returns, or stops at an allocation failure, with `TABLE` built or not and the claim's blocks `bl` live, then
the claim has a confined walk (`OnceGo`) that keeps these blocks, in some order (the memory fixes the blocks: `GInv.live_perm`).
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- **The return of a claim's ghost run**, entered at `m`: the registers, and a state of the ghost runtime `rt` with the claim's blocks `bl`, the shared blocks `F` and those
of `TABLE`, if it is built, live. `Fact` is the claim's effect. -/
def GhostRet [Kraken.Labels] (rt : Runtime) (F : List Region) (m : MachineData) (Fact : List Region → DataMem → Prop) (s : MachineState) : Prop :=
  s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ (∀ g, calleeSaved g = true → s.data.regs.get64 g = m.regs.get64 g) ∧ s.data.df = false ∧
    ∃ (σ : RtState) (tb : Option GPowHdr) (bl : List Region), RtAt rt σ s.data.dmem ∧ DlogTableAt σ s.data.dmem tb ∧ σ.live.Perm (bl ++ F ++ tableNew none tb) ∧
      Fact bl s.data.dmem

/-- **The return of the claim's walk**: `Fact` of its blocks, in memory that agrees with the state's on what the claim reads. -/
def GoRet [Kraken.Labels] (S : Nat) (R W : BitVec 64 → Prop) (m : MachineData) (Fact : List Region → DataMem → Prop) (bs : List Region) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ (∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g) ∧ st.data.df = false ∧
    ∃ bl d, bs.Perm bl ∧ Fact bl d ∧ ∀ q, AllocRd S R W m bs q → st.data.dmem.get? q = d.get? q

end

public section

variable [Host] {F : List Region} {S : Nat} {tb : BitVec 64} {R W Z : BitVec 64 → Prop} {m : MachineData}

/-- **The claim's confined walk from its ghost run** (see the module's docstring), the ghost run's stop set `P` named. `hst`: `P` reads the PC and the registers only. -/
theorem ClaimTable.goAt (rt : Runtime) {entry : Int64} {P stop : MachineState → Prop} (h : ClaimTable F S R W Z m m.dmem)
    (hP : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → P st)
    (hst : ∀ s st : MachineState, st.pc = s.pc → st.data.regs = s.data.regs → P s → stop st)
    (hgot : ∀ l ∈ runtimeSyms, WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8)
    (hgp : runtimeSyms.Pairwise fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8)
    (hF : ∀ b ∈ F, Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ b.2 < 2 ^ 63 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64)
    (hFp : F.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) (hFo : ∀ q, InWords F q → ¬ GBase S R W (tableCellZ Z).B m q) (hFg : ∀ b ∈ F, GotApart b.1 b.2)
    {Fact : List Region → DataMem → Prop}
    (hrun : ∀ (g : DataMem) (σ : RtState), RtAt (ghostRt rt S tb R W (tableCellZ Z).B m) σ g → σ.live = F → DlogTableAt σ g none →
      (∀ q, AllocRd S R W m [] q ∨ AnyGot q ∨ InWords F q → g.get? q = m.dmem.get? q) → (∀ q, (g.get? q).isSome) →
      Eventually (onceCfg (tableCellZ Z) F rt S tb R W m).tr (fun s ↦ P s ∨ GhostRet (ghostRt rt S tb R W (tableCellZ Z).B m) F m Fact s) ⟨{ m with dmem := g }, entry⟩) :
    ∃ k, OnceGo (tableCellZ Z) rt S tb (RdF R F) W m stop (GoRet S (RdF R F) W m Fact) k [] .closed ⟨m, entry⟩ := by
  obtain ⟨g, σ, h1, h2, h3, h4, h5⟩ := h.start (tb := tb) rt (st := ⟨m, entry⟩) hgot hgp hF hFp hFo hFg
  obtain ⟨k, hk⟩ := once_go h.cell (fun st h1 h2 ↦ hst st st rfl rfl (hP st ⟨h1, h2⟩)) (hrun g σ h2 h3 h4 h5 h1.sim.full) [] .closed ⟨m, entry⟩ rfl h1
  refine ⟨k, hk.stops (fun bs st hE ↦ ?_) k [] .closed _⟩
  obtain ⟨g', hq, hdata, hpc, hag, md, σ1, hop, hmode, hi, hla, hperm⟩ := hE
  rcases hq with hq | ⟨q1, q2, q3, q4, σ2, tb', bl, hrt, htab, hlive, hfact⟩
  · exact .inl (hst g' st hpc (by rw [hdata]) hq)
  have hr : ∀ r, st.data.regs.get64 r = g'.data.regs.get64 r := fun r ↦ by rw [hdata]
  refine .inr ⟨hpc.trans q1, (hr .rsp).trans q2, fun r hr' ↦ (hr r).trans (q3 r hr'), by rw [hdata]; exact q4, bl, g'.data.dmem, ?_, hfact, hag⟩
  have key : (bs ++ md.blocks F).Perm (bl ++ F ++ tableNew none tb') := hperm.symm.trans ((hi.live_perm hrt.1 hla hrt.2.1).trans hlive)
  cases md with
  | run o => exact nomatch hop
  | closed =>
    cases tb' with
    | none =>
      rw [show tableNew none none = [] from rfl, List.append_nil] at key
      exact (List.perm_append_right_iff F).mp key
    | some t => exact absurd (tableCell_named htab).1 hmode
  | seen hs =>
    cases tb' with
    | none =>
      have e0 := hmode.1.2
      have e3 : WordAt g'.data.dmem tableCell.a 4 3 := htab.2.2.2.2
      have := e0.symm.trans e3.2
      omega
    | some t =>
      have e : hs = t.blocks ProverAsm.Model.Hints.babyTable := hmode.2.1.symm.trans (tableCell_named htab).2
      rw [show tableNew none (some t) = t.blocks ProverAsm.Model.Hints.babyTable from rfl, ← e, List.append_assoc] at key
      exact (List.perm_append_right_iff (F ++ hs)).mp key

/-- **`goAt` for a run that may stop at each allocation failure's entry.** -/
theorem ClaimTable.go (rt : Runtime) {entry : Int64} {stop : MachineState → Prop} (h : ClaimTable F S R W Z m m.dmem) (hst : ∀ st, AtAllocFailure st → stop st)
    (hgot : ∀ l ∈ runtimeSyms, WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8)
    (hgp : runtimeSyms.Pairwise fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8)
    (hF : ∀ b ∈ F, Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ b.2 < 2 ^ 63 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64)
    (hFp : F.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) (hFo : ∀ q, InWords F q → ¬ GBase S R W (tableCellZ Z).B m q) (hFg : ∀ b ∈ F, GotApart b.1 b.2)
    {Fact : List Region → DataMem → Prop}
    (hrun : ∀ (g : DataMem) (σ : RtState), RtAt (ghostRt rt S tb R W (tableCellZ Z).B m) σ g → σ.live = F → DlogTableAt σ g none →
      (∀ q, AllocRd S R W m [] q ∨ AnyGot q ∨ InWords F q → g.get? q = m.dmem.get? q) → (∀ q, (g.get? q).isSome) →
      Eventually (onceCfg (tableCellZ Z) F rt S tb R W m).tr (fun s ↦ AtAllocFailure s ∨ GhostRet (ghostRt rt S tb R W (tableCellZ Z).B m) F m Fact s) ⟨{ m with dmem := g }, entry⟩) :
    ∃ k, OnceGo (tableCellZ Z) rt S tb (RdF R F) W m stop (GoRet S (RdF R F) W m Fact) k [] .closed ⟨m, entry⟩ :=
  h.goAt rt (fun _ h ↦ h.1) (fun _ _ hpc _ ⟨l, hl, e⟩ ↦ hst _ ⟨l, hl, hpc.trans e⟩) hgot hgp hF hFp hFo hFg hrun

end

#guard_axioms ClaimTable.go
#guard_axioms ClaimTable.goAt

end ProverX64V3Clmul.Hints
