module

public import ProverAsm.Runtime.X64.Topology.HashSet.Kit
public import Elf.X64.Sym.Access
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.AccFrame
import ProverAsm.Heavy

/-!
# Walks that write only given bytes

`HashSet.wstep` for the steps `OnlyW Wr`: each step of the walk writes only bytes of `Wr`.
-/

namespace ProverAsm.Runtime.LibcWitness.StopFull

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo
open ProverAsm.Runtime.Topo.HashSet

/-- **A step that writes only bytes of `Wr`.** -/
public abbrev OnlyW [Host] (Wr : BitVec 64 → Prop) : MachineState → (MachineState → Prop) → Prop := step1Acc (fun _ ↦ True) Wr Host.exe

public section
variable [Host] {Wr : BitVec 64 → Prop} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {i j : Nat}

/-- **A walk that writes only `Wr`**, by its leaves. -/
theorem walkE0 {S : SState} {lv : List Leaf} (hp : NativeRustcX64.Placed code k) (hw : run code jt cuts i S = some lv) {env : Env} (hwf : env.WFRo)
    (hWr : ∀ p, env.Wr p → Wr p) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop} (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Eventually (OnlyW Wr) R st') : Eventually (OnlyW Wr) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact ((run_reachesE hp hw hwf hret hm).accMono (fun _ _ ↦ trivial) hWr).bindR fun st' ⟨lf, hlf, h⟩ ↦ cont lf hlf st' h

/-- **A walk that writes only `Wr`**, by its leaves: what each keeps of memory. -/
theorem walkE {S : SState} {lv : List Leaf} (hp : NativeRustcX64.Placed code k) (hw : run code jt cuts i S = some lv) {env : Env} (hwf : env.WFRo)
    (hWr : ∀ p, env.Wr p → Wr p) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true) {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Kept env.mem0 st'.data.dmem → SameOutside env.mem0 st'.data.dmem (InLim env lim) → Eventually (OnlyW Wr) R st') :
    Eventually (OnlyW Wr) R st :=
  walkE0 hp hw hwf hWr hret hpc hm fun lf hlf st' h ↦ cont lf hlf st' h (h.1.kept_ro hwf) (h.1.sameOutside_within hwf (List.all_eq_true.mp hlim lf hlf))

/-- **A run that writes only `Wr`** has the other bytes at its end. -/
theorem sameW {P : MachineState → Prop} {s : MachineState} (h : Eventually (OnlyW Wr) P s) : Eventually (OnlyW Wr) (fun st ↦ P st ∧ SameOutside s.data.dmem st.data.dmem Wr) s := by
  induction h with
  | done s hp => exact .done _ ⟨hp, fun _ _ ↦ rfl⟩
  | step s mid hs _ ih =>
    exact .step _ _ (step1Acc_frame hs) fun s' h' ↦ (ih s' h'.1).monoR fun _ h ↦ ⟨h.1, fun p hp ↦ (h.2 p hp).trans (h'.2 p hp)⟩

variable {F S : Nat} {m0 : MachineData} {Ws Rs : List Blk}

/-- **`HashSet.wstep` for the steps `OnlyW Wr`**, where the frame with the return address and the written ranges are in `Wr`. -/
theorem wstepE {sizes ro : List Nat} {regs : List (Reg64 × Sym)} {labs : List (Label × Nat)} {kn : List Write}
    {al : List (Sym × Nat × Int)} {bd : List (Sym × Nat)} {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jt cuts i (wst sizes ro regs labs kn al bd) = some lv) {st : MachineState}
    (hwf : (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).WFRo)
    (hWF : ∀ i < F + 8, Wr (fr F m0 + BitVec.ofNat 64 i)) (hWs : ∀ w ∈ Ws, ∀ i < w.2, Wr (w.1 + BitVec.ofNat 64 i))
    (hpc : st.pc = Host.addrOf (k + i))
    (hj : retsTo j lv = true) (hro : ro = List.range' (Ws.length + 1) Rs.length)
    (hsz : RegionsOk sizes ((fr F m0, F + 8) :: (Ws ++ Rs)))
    (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 =
      p.2.eval (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)) regs)
    (hl : AllOf (fun p ↦ (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2 =
      (Kraken.Labels.label! p.1).toBitVec) labs)
    (hk : ∀ w ∈ kn, ∀ i < w.n, st.data.dmem.get? ((wenv F m0 Ws Rs st.data
      (Host.addrOf (k + j)).toBitVec).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)) i))
    (ha : AllOf (fun p ↦ p.1.eval (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) =
      (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hb : AllOf (fun p ↦ (p.1.eval (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)).toNat < p.2) bd)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) k st' →
      Kept st.data.dmem st'.data.dmem →
      SameOutside st.data.dmem st'.data.dmem
        (InLim (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) lim) → Eventually (OnlyW Wr) R st') :
    Eventually (OnlyW Wr) R st := by
  subst hro
  refine walkE hp hw hwf ?_ (retsTo_ok hj rfl) hpc ?_ lim hlim cont
  · rintro p ⟨r, b, n, hreg, hnr, i, hi, rfl, -⟩
    have hreg' : ((fr F m0, F + 8) :: (Ws ++ Rs))[r]? = some (b, n) := hreg
    have hnr' : r ∉ List.range' (Ws.length + 1) Rs.length := hnr
    rcases r with _ | r
    · cases hreg'
      exact hWF i hi
    · rw [List.getElem?_cons_succ] at hreg'
      by_cases hlt : r < Ws.length
      · rw [List.getElem?_append_left hlt] at hreg'
        exact hWs _ (List.mem_of_getElem? hreg') i hi
      · refine absurd (List.mem_range'_1.2 ⟨by omega, ?_⟩) hnr'
        have := (List.getElem?_eq_some_iff.1 hreg').1
        rw [List.length_append] at this
        omega
  · exact { match_ofMachine_ro hsz hr hl hb ha with known := hk }

end

end ProverAsm.Runtime.LibcWitness.StopFull
