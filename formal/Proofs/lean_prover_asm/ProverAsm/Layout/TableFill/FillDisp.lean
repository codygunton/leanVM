module

public import ProverAsm.Layout.TableFill.FillCold
public import ProverX64V3Clmul.Runtime.DispKit.Spec

/-!
# `Table::fill`'s dispatch from the kit's

`fillDisp_of`: a fill whose dispatch site fits lane B's kit (`DispCode`, `InlCode`) at the kit's head
(`AtHeadR`) with the job's environment in the kit's frame (`FillHead`) meets `FillDisp`: from `__tls_get_addr`'s return
to a stop or the dispatch's end (`cBack`) with `DoneP`, under `drain`'s contract on the
fill's job (`FillDrainSpec`), the trampolines' (`FillJobSpec`) and the futex wake's. The pool is ready at the head
(`fillDisp_ready`), or not set up and the dispatch has fewer than two tasks (`fillDisp_cold`).
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout ProverX64V3Clmul.DispKit
open ProverAsm.Commit.X64 (InRange.exists inRange_add not_inRange_of_apart')
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Model.Witness.Tables (TableKind runRows)

public section

section
variable [Host]

/-- **A fill's dispatch from the kit's**, on a ready pool. -/
theorem fillDisp_ready {code : List Directive} {K : DispSite} (D : DispCode code K) (I : InlCode code K D.rs) {k : Nat}
    (hp : Placed code k) {O : Offs} {c : Call} (he : Entry c) (hr : c.Th = c.T) (hO : FrameNums O c) (hK : K.fsz = O.fsz + 16)
    (h56 : 56 ≤ O.fsz) (htb : c.sc.tbs 0 = c.tb) (hvt : (K.vt, K.tramp) ∈ tableFillVtables)
    (htr : K.tramp = fillTrampoline c.kind) {v : TableVtable} (hkind : (v, c.kind) ∈ tableKinds)
    (hsl : ∀ s ∈ K.slots, s.1 + s.2.1 + 56 ≤ K.fsz) {cT : Cut2} (hsh : HeadShape O cT) (hborn : 0 ∉ cT.born)
    (hsv : ∀ w ∈ savedWords O, w ∈ cT.words) {P : (Nat → BitVec 64) → MachineData → Prop} {Sr res : Nat}
    (hPT : ∀ g d, P g d → AfterTls c Sr res g d) {Sj Sw : Nat} (hSj : Sj + drainFrame + 8 ≤ c.S - O.fsz)
    (hSw : Sw + 8 ≤ c.S - O.fsz) (hdrain : FillDrainSpec c.rt Sj c.sc.off c.cell)
    (hjob : FillJobSpec c.rt Sj c.sc.off c.cell) (hwake : FutexWakeSpec Sw)
    (hhead : ∀ g st, At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cT P g st →
      ∃ y, FillHead O K c y st.data ∧ y.data = K.e (kctx O c 0) ∧
        (c.a.height + runRows - 1) / runRows < 2 ^ 64 ∧
        ∀ w0 T, AtHeadR K k (kctxT O c w0 T) ((c.a.height + runRows - 1) / runRows) st) :
    FillDisp k O cT (cBack O K.done) c P := by
  intro g st hA
  have hS : O.fsz ≤ c.S := by have := hO.le; omega
  obtain ⟨σc, hd⟩ := headMem_of he hS hA hsh (hPT g st.data hA.p)
  obtain ⟨y, hH, hy, hlt, hhR⟩ := hhead g st hA
  obtain ⟨w0, hw0, hw0T⟩ := he.pool.facts.2.2.1
  have hI := headInv_of he hr hO hK htb hvt hd hw0 hw0T
  have hh : AtHeadK K k (kctx O c w0) σc c.sc.lines ((c.a.height + runRows - 1) / runRows) st := (hhR w0 c.T).headK hI
  set n := (c.a.height + runRows - 1) / runRows with hn
  have hJ : K.job (kctx O c w0) n = fillJob c.kind y.data (addrOf K.vt) c.a.height := by
    simp only [DispSite.job, fillJob, htr, hy]
    rfl
  -- the kit's dispatch, stopping only where `drain` or the trampoline does (`AtStop`, their contracts' stops)
  have hdisp := disp_specKIn AtStop D I k (kctx O c w0) n Sj Sj Sw (fillBf c) (FillValN c.kind c.a c.T)
    (fun σ lines m ↦ FillDrainPre c.rt Sj c.T c.sc.tbs c.sc.off c.cell c.kind y c.a (fillBf c) σ lines m)
    (fun σ lines m ↦ FillTrampPre c.rt Sj c.T c.sc.tbs c.sc.off c.kind y c.a (fillBf c) n σ lines m)
    hp hSj (by show Sj + 8 ≤ c.S - O.fsz; omega) hSw hwake c.sc.lines σc st (fillBf_off he hO hK hd hH w0)
    (by rw [hJ]; exact hdrain v c.kind hkind c.T c.sc.tbs y (addrOf K.vt) c.a w0 (fillBf c) σc c.sc.lines he.pool.facts.2.2.2.2.2.2)
    (fun st' h ↦ drainPre_of he hO hK hd (.of_inv hI) hH h hSj)
    (by
      have ht := fill_tramp (y := y) (a := c.a) hjob hkind (T := c.T) (tbs := c.sc.tbs) (vt := addrOf K.vt) (w0 := w0)
        (n := n) (Bf := fillBf c) (σ := σc) (lines := c.sc.lines) he.pool.facts.2.2.2.2.2.2
      have he' : (fillJob c.kind y.data (addrOf K.vt) c.a.height).entry = Kraken.label! K.tramp := by
        simp only [fillJob, htr]
      rw [he', hy] at ht
      exact ht)
    (fun st' h ↦ trampPre_of he hO hK hd (.of_inv hI) hH h (by show Sj + 8 ≤ c.S - O.fsz; omega) rfl hlt) (fillVal_empty he hd hH) hh
  exact hdisp.mono fun st' h ↦ h.imp_right fun ⟨σ', lines', hD⟩ ↦ ⟨g,
    fill_back he hO hK hd hH (.of_inv hI) h56 hsl hsh hborn hsv rfl hA hD.pc hD.rsp hD.same.1 hD.same.2
      (doneP_of he hO hK hd hI hH hr (fun s hs ↦ by have := hsl s hs; omega) hD g)⟩

/-- **A fill's dispatch from the kit's**, on a ready pool, or of fewer than two tasks on one not set up. What is left is
the dispatch that sets the pool up itself (`TableFillSetup`). -/
theorem fillDisp_of {code : List Directive} {K : DispSite} (D : DispCode code K) (I : InlCode code K D.rs) {k : Nat}
    (hp : Placed code k) {O : Offs} {c : Call} (he : Entry c) (hr : c.Th = c.T ∨ c.a.tasks < 2) (hO : FrameNums O c) (hK : K.fsz = O.fsz + 16)
    (h56 : 56 ≤ O.fsz) (hitR : K.itRegs ≠ []) (htb : c.sc.tbs 0 = c.tb) (hvt : (K.vt, K.tramp) ∈ tableFillVtables)
    (htr : K.tramp = fillTrampoline c.kind) {v : TableVtable} (hkind : (v, c.kind) ∈ tableKinds)
    (hsl : ∀ s ∈ K.slots, s.1 + s.2.1 + 56 ≤ K.fsz) {cT : Cut2} (hsh : HeadShape O cT) (hborn : 0 ∉ cT.born)
    (hsv : ∀ w ∈ savedWords O, w ∈ cT.words) {P : (Nat → BitVec 64) → MachineData → Prop} {Sr res : Nat}
    (hPT : ∀ g d, P g d → AfterTls c Sr res g d) {Sj Sw : Nat} (hSj : Sj + drainFrame + 8 ≤ c.S - O.fsz)
    (hSw : Sw + 8 ≤ c.S - O.fsz) (hdrain : FillDrainSpec c.rt Sj c.sc.off c.cell)
    (hjob : FillJobSpec c.rt Sj c.sc.off c.cell) (hwake : FutexWakeSpec Sw)
    (hhead : ∀ g st, At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cT P g st →
      ∃ y, FillHead O K c y st.data ∧ y.data = K.e (kctx O c 0) ∧
        (c.a.height + runRows - 1) / runRows < 2 ^ 64 ∧
        ∀ w0 T, AtHeadR K k (kctxT O c w0 T) ((c.a.height + runRows - 1) / runRows) st) :
    FillDisp k O cT (cBack O K.done) c P := by
  by_cases h : c.Th = c.T
  · exact fillDisp_ready D I hp he h hO hK h56 htb hvt htr hkind hsl hsh hborn hsv hPT hSj hSw hdrain hjob hwake hhead
  · exact fillDisp_cold D I hp he (Ne.symm h) (hr.resolve_left h) hO hK h56 hitR hvt htr hkind hsl hsh hborn hsv
      hPT (by omega) hjob hhead

end

end

end ProverAsm.Layout.TableFill
