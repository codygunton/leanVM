module

public import ProverX64V3Clmul.Shim.PoolEntry.PlacementStatement
public import ProverAsm.Layout.TableFill.Job
public import ProverAsm.Bus.X64.Sort.Stop
import ProverX64V3Clmul.Shim.PoolEntry.Placement

/-!
# A table's fill keeps the pool's placement

`fillReturn_of_clause`: a fill that meets its contract (`FillClauseAt`) returns as `P05TableFillReturn` says, from `Entry`.
-/

namespace ProverX64V3Clmul.Shim.PoolEntry

open NativeRustcX64 Wave0.Runtime
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Layout.TableFill

public section

/-- **What a dispatch reads and the threads use is data memory.** -/
theorem fill_use_mapped [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {rs ro : List (BitVec 64 × Nat)} {m : MachineData} {q : BitVec 64}
    (hr : RtPre rt S σ m) (h : PoolReady σ T p wp cell sc m.dmem) (hs : SharedApart σ S p wp T cell sc rs m ro)
    (hpn : Mapped m.dmem (addrOf globalPanicCountLabel) 8)
    (hq : DispatchReads p wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q) : (m.dmem.get? q).isSome := by
  obtain ⟨⟨h1, h2, h3, h4, -, -, h7, h8, -⟩, -⟩ := h
  rcases hq with (hq | hq | hq | hq | hq) | ⟨i, hi, ⟨hT, h0, ho, hq⟩ | hq⟩ | ⟨hT, hq⟩
  · exact (h2 hq.1).pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq
  · exact BarFix.mapped (ProverX64V3Clmul.Runtime.TopologyAt.mapped h1) hq
  · exact BarFix.mapped h8 hq
  · exact BarFix.mapped h3.1 hq
  · exact BarFix.mapped hpn hq
  · exact BarFix.mapped (hr.2.2.1.2.2 _ ((h7 hT).2.2.1 i hi ho).1).1 hq
  · exact ((h4 i hi).2.2.2.2.2.1 q (.inl hq)).1
  · exact (hs.2.2.2.2.2 hT).1 q (.inl hq)

/-- **A fill keeps the pool's placement.** -/
theorem fillS_placed [Host] {rt : Runtime} {S : Nat} {cell tb : BitVec 64} {off : Nat} {v : Kraken.Label} {kind : ProverAsm.Model.Witness.Tables.TableKind}
    {Stp : MachineState → Prop} (h : FillClauseAt rt S cell tb off v kind Stp) (σ : RtState) (T : Nat) (p wp : BitVec 64) (sc : Scratches) (a : ProverAsm.Contract.Layout.FillArgs) (ho : sc.off = off)
    (hst : ProverAsm.Contract.Layout.FillStop a.trace a.prog Stp) (hok : StopsOk Stp) :
    ProverAsm.Bus.X64.Sort.SpecS Stp (Kraken.label! v)
      (fun m ↦ ProverAsm.Layout.TableFill.Entry ⟨rt, S, σ, T, p, wp, cell, tb, sc, kind, a, m, none⟩ ∧ PoolPlacement σ T p wp cell sc m.dmem)
      (fun m m' ↦ FillPost ⟨rt, S, σ, T, p, wp, cell, tb, sc, kind, a, m, none⟩ m' ∧
        ∀ σ' lines, DispatchRt rt σ σ' p wp cell T sc [] lines m m' → PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem) := by
  rintro m ⟨hE, hP⟩
  refine (h σ T p wp sc a ho hst hok m hE).mono fun st hst ↦ hst.imp_left fun ⟨h1, h2, hF⟩ ↦ ⟨h1, h2, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hb, -⟩ := id hF
  refine ⟨hF, fun σ' lines hd ↦ p05_preservePlacement rt cell σ σ' T p wp sc [] lines m st.data hP hd (fun q hq ↦ ?_) hb⟩
  have hn : ¬ InRegions ([] : List (BitVec 64 × Nat)) q := fun ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil
  have hrdy : PoolReady σ T p wp cell sc m.dmem := hE.ready
  have pc : Mapped m.dmem (addrOf globalPanicCountLabel) 8 := hrdy.1.2.2.2.2.2.2.2.2.1
  rcases hq with hq | hq | hq
  · exact ⟨fill_use_mapped hE.rtPre hrdy hE.shared pc (.inl hq), (hE.shared.2.2.2.1 q (.inl hq)).2.1, hn⟩
  · exact ⟨fill_use_mapped hE.rtPre hrdy hE.shared pc (.inr hq), (hE.shared.2.2.2.1 q (.inr hq)).2.1, hn⟩
  · have hu := (hE.src q (.inr (.inr (.inr (.inl hq))))).1
    exact ⟨hu.mapped, hu.off.1, hn⟩

section
variable [Host] {rt : Runtime} {Sf : Nat} {cell tb : BitVec 64} {off : Nat}

/-- **The return of `P05TableFillReturn`, from `Entry` and the fill's contract.** -/
theorem fillReturn_of_clause {v : Kraken.Label} {kind : ProverAsm.Model.Witness.Tables.TableKind} {Stp : MachineState → Prop} (hf : FillClauseAt rt Sf cell tb off v kind Stp)
    (σ : RtState) (T : Nat) (p wp : BitVec 64) (sc : Scratches) (a : ProverAsm.Contract.Layout.FillArgs) (hoff : sc.off = off)
    (hst : ProverAsm.Contract.Layout.FillStop a.trace a.prog Stp) (hok : StopsOk Stp) :
    ProverAsm.Bus.X64.Sort.SpecS Stp (Kraken.label! v)
      (fun m ↦ ProverAsm.Layout.TableFill.Entry ⟨rt, Sf, σ, T, p, wp, cell, tb, sc, kind, a, m, none⟩ ∧ PoolPlacement σ T p wp cell sc m.dmem)
      (fun m m' =>
        let ctx := reg m .rsi
        let cols := kind.fill (a.ctx kind) a.out
        ∃ σ' lines, DispatchPostAt rt Sf σ σ' p wp cell T sc
          (fun q => InRegions a.regions q ∨ InRange (ctx + 96#64) 8 q ∨
            InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m'.dmem) q)
          m.dmem lines m m' ∧
          PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem ∧
          WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ GPowTablesAt σ' m'.dmem ∧
          ProverAsm.Statement.Commit.UsizeAt m'.dmem (ctx + 96#64) kind.nCommittedColumns ∧
          ∀ i (h : i < a.windows.length), a.windows[i].2 = a.height →
            ProverAsm.Statement.Commit.KsAt m'.dmem a.windows[i].1 (cols.getD i #[]).toList) := by
  rintro m ⟨hE, hP⟩
  refine (fillS_placed hf σ T p wp sc a hoff hst hok m ⟨hE, hP⟩).mono
    fun st hst ↦ hst.imp_left fun ⟨k1, k2, hF, hP'⟩ ↦ ⟨k1, k2, ?_⟩
  obtain ⟨σ1, l1, hd1, -, -, -, hit, hu, hw, hg, -, -, -⟩ := hF
  exact ⟨σ1, l1, ⟨hd1.1, hd1.2.1, hd1.2.2.1, fun q hq ↦ hd1.2.2.2 q fun hx ↦ hq (hx.imp_right fun hx ↦ hx.elim .inl fun hx ↦ .inr (.inl hx))⟩, hP' σ1 l1 hd1.1, hit, hg, hu, hw⟩

end

end

#guard_axioms fillReturn_of_clause

end ProverX64V3Clmul.Shim.PoolEntry
