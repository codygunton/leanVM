module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Callees
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutTableTable3
public meta import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutTableTable3
import ProverAsm.Heavy

/-!
# `drop_glue::<[Table]>` on no table

`dropNoTable`: the drop of an empty slice of tables returns and writes nothing but its stack. It needs 96 bytes of stack.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.TablesDrop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverX64V3Clmul.Verifier.LayoutTableTable3

set_option Elab.async false

@[expose] public section

/-- The entry: the frame, and `free`'s slot. -/
def n0 : Cut2 := startC 96 [] ["free"] 0 []

sym_walk wN := run code (jumpTable code) [25] n0.i n0.S

theorem ckN : retCk 96 2 [] n0 wN.S0 [(0, 0, 96)] = true := by decide +kernel

end

public section

/-- **The drop of no table**, from the placement of its code. -/
theorem dropNoTable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S k : Nat} (hp : Placed code k) (hS : 96 ≤ S) :
    CTo Stp rt S dropTablesLabel (fun _ ↦ []) (fun _ ↦ []) [] (fun _ m ↦ reg m .rsi = 0) fun _ came _ ↦ came = [] := by
  intro σ m ⟨h, h0⟩
  rw [show Kraken.label! dropTablesLabel = Host.addrOf k from hp.label (j := 0) rfl]
  obtain ⟨r0, C⟩ := CallOk.pm (objs := []) (F := 96) (wl := []) h hS fun _ h ↦ nomatch h
  have hob : ObjOk (Pm.mk rt S 96 σ m [] [] r0) [] [] := CallOk.obj (objs := []) h fun _ h ↦ nomatch h
  have hA := AtO.start (k := k) (syms := ["free"]) (ret := 0) (ro := []) (cs := []) (bd := []) (P := fun _ _ ↦ True) C hob
    (by simp [runtimeSyms]) (by simp [CstOk]) (by simp) (by show 8 ≤ 96; decide) fun _ _ ↦ trivial
  have h4 : startG (Pm.mk rt S 96 σ m [] [] r0) ["free"] [] 4 = 0 := (hA.fixed.regs .rsi).trans h0
  refine At2.walk hp hA (cuts := [25]) (jt := jumpTable code) wN ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (.inl ?_), fun st1 ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · obtain ⟨a1, a2, σ2, E, -⟩ := AtO.ret C hA hm hpc ckN
    exact ⟨a1, a2, σ2, [], E, rfl⟩
  · have : (startG (Pm.mk rt S 96 σ m [] [] r0) ["free"] [] 4 == (0 : BitVec 64)) = false := by
      have h := hc.1
      simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, ext_W64] at h
      exact h
    rw [h4] at this
    cases this

end

#guard_axioms dropNoTable

end ProverAsm.Bus.X64.LayoutOf.Tail.TablesDrop
