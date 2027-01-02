module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvStep

/-!
# The merge's events in `segments::run` (x86-64): from a page's slot to its cell

The events' code has one instruction pair for every cell it touches: load the page's address from the page table, shift
the cell's place. `EvM.page` takes it once, for the eight sites (`pgSites`); each site gives its walk and its edge.

- `EvM.cellVals`: a cell's fields as the template at the cell's cut reads them.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Event)
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Execute.SegRun (CellAt cellBytes pageCells)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (off32)

public section

/-- Every cut of the events knows the `Mem`'s words. -/
theorem evT_memW {i : Nat} {ro : List Nat} {ws : List (Nat × List (Sym × Int))} :
    ∀ w ∈ memW, w ∈ (evT i ro ws).words := fun _ hw ↦
  List.mem_append_right _ (List.mem_append_right _ hw)

variable [Host] {F : EvFix} {l : List Event} {m mo : Mem GPow} {g : Nat → BitVec 64} {st : MachineState}

/-- **From the slot of cell `k`'s page to the cell**: the walk `hw` loads the page's address into `pg` and shifts the
cell's place in `of`; it writes nothing. -/
theorem EvM.page [ObPin] (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) {i i' : Nat} {b pg of : Reg64}
    (h : EvM F (evPg i b) [] l m mo g st) {k : Nat} (hk : k < mo.used) (hg : PgAt k g)
    (hof : reg st.data of = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 k)) {S : SState}
    (hw : run code jumpTargets evCuts (evPg i b).i (evPg i b).S = some [⟨[], S, .at i'⟩])
    (hwr : writesWithin S scrLim = true) (hmem : S.mem = []) (hrp : S.reg pg = some (.load 14 0 8))
    (hro : S.reg of = some (.bin .shl .W32 (.reg of) (.lit 5))) {gs : List (Nat × Sym)}
    (hgs : gs = [(46, .bin .add .W64 (.load 14 0 8) (.bin .shl .W32 (.reg of) (.lit 5)))])
    (hok : edgeOk2 gs (evPg i b) (evCl i' pg of) 14 S Serial.writable = true)
    (hcov : ((evPg i b).dirty ++ Serial.writable).all (covered gs [] (evPg i b) (evCl i' pg of)) = true)
    {R : MachineState → Prop}
    (kC : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvM F (evCl i' pg of) [] l m mo g' st' →
      g' 65 = g 65 ∧ g' 46 = reg st'.data pg + reg st'.data of →
      ClAt k g' st'.data.dmem → st'.data.dmem = st.data.dmem →
      Match ((evPg i b).envAt F.c.k g st.data) S st'.data → Eventually (step1 Host.exe) R st')
    (hi : i ∉ FenceAt.B 3626 code jumpTargets evCuts := by decide +kernel) :
    Eventually (step1 Host.exe) R st := by
  subst hgs
  have hrs : (evPg i b).rs = Serial.baseRs ++ outR :: [(46, 8)] := rfl
  obtain ⟨-, pa, hpa, -⟩ := (h.cell hL hrs evT_memW).2.2.2.2 k hk
  have hb14 : ((evPg i b).envAt F.c.k g st.data).base 14 = g 46 :=
    Env.base_eq (n := 8) (show ((evPg i b).regions g)[14]? = _ by rw [regions_of h.base hrs]; rfl)
  have hld : (Sym.load 14 0 8).eval ((evPg i b).envAt F.c.k g st.data) = pa := by
    refine (SegWalk.Arith.Back.Get.load_of (v := pa.toNat) hb14 ?_).trans (Trace.ofNat_toNat' pa)
    rw [hg, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hpa
  have hsh : (Sym.bin .shl .W32 (.reg of) (.lit 5)).eval ((evPg i b).envAt F.c.k g st.data) =
      BitVec.ofNat 64 (cellBytes * (k % pageCells)) := by
    show BinOp.apply .shl .W32 (reg st.data of) (BitVec.ofNat 64 5) = _
    rw [hof, off32]
  refine At2.walkB (hi := hi) hp h.at2 hw ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨h1, h2⟩ := h.toCell hL hrs evT_memW hm hwr hpc (fun q hq ↦ by
    obtain rfl := List.mem_singleton.mp hq
    show 45 ≤ 46
    decide) hok hcov rfl rfl hk hpa (by
    show BinOp.apply .add .W64 ((Sym.load 14 0 8).eval _) ((Sym.bin .shl .W32 (.reg of) (.lit 5)).eval _) = _
    rw [hld, hsh, Trace.add_apply]) ((hm.regs pg _ hrp).trans hld) ((hm.regs of _ hro).trans hsh)
  refine kC _ st' h1 ⟨rfl, ?_⟩ h2 (hm.dmem_eq_ro h.at2.wf hmem) hm
  rw [show reg st'.data pg = _ from hm.regs pg _ hrp, show reg st'.data of = _ from hm.regs of _ hro]
  exact Trace.add_apply _ _

/-- **A cell's fields** as a cut with its window (region `14`) reads them. -/
theorem EvM.cellVals [ObPin] (hL : Layout F.c) {i : Nat} {pg of : Reg64} (h : EvM F (evCl i pg of) [] l m mo g st) {k : Nat}
    (hk : k < mo.used) (hc : ClAt k g st.data.dmem) :
    CellAt st.data.dmem (g 46) (mo.cells k) ∧
      CellVals (mo.cells k) ((Sym.load 14 0 8).eval ((evCl i pg of).envAt F.c.k g st.data))
        ((Sym.load 14 8 8).eval ((evCl i pg of).envAt F.c.k g st.data))
        ((Sym.load 14 16 8).eval ((evCl i pg of).envAt F.c.k g st.data))
        ((Sym.load 14 24 4).eval ((evCl i pg of).envAt F.c.k g st.data))
        ((Sym.load 14 28 1).eval ((evCl i pg of).envAt F.c.k g st.data)) := by
  have hrs : (evCl i pg of).rs = Serial.baseRs ++ outR :: [(46, 32)] := rfl
  obtain ⟨-, pa, hpa, -, -, hC⟩ := (h.cell hL hrs evT_memW).2.2.2.2 k hk
  obtain ⟨pa', hpa', h46⟩ := hc
  obtain rfl : pa' = pa := BitVec.eq_of_toNat_eq (hpa'.2.symm.trans hpa.2)
  rw [← h46] at hC
  have hb14 : ((evCl i pg of).envAt F.c.k g st.data).base 14 = g 46 :=
    Env.base_eq (n := 32) (show ((evCl i pg of).regions g)[14]? = _ by rw [regions_of h.base hrs]; rfl)
  exact ⟨hC, CellVals.of_load (o := 0) hb14 (by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hC)⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
