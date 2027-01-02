module

public import ProverAsm.Bus.X64.LeafFns.Kit
public import ProverAsm.Bus.X64.LeafFns.Layout.Kit
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Contract
import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ret
public import ProverAsm.Bus.X64.Sort.Stop
public import Bridge.ProverX64V3Clmul.Code.Verifier.MultilinearStackOffsets
public meta import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.MultilinearStackOffsets
import ProverAsm.Heavy

/-!
# `stack_offsets` of no sizes

With no sizes, `stack_offsets` reads nothing at its pointer: it writes an empty `Vec` and the log-size 0. `layout` of no
blocks calls it with the dangling pointer 8, of which the contract `StackOffsetsPre` asks that no constant of the image has
it inside. `empty_to` asks nothing of the pointer. `SoPre` is the precondition of both cases.
-/

namespace ProverAsm.Bus.X64.LeafLayout

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk null_test inRegions_nil inRegions_one leafWord)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le)
open ProverAsm.Bus.X64.LayoutOf.StackOffsets

set_option Elab.async false

@[expose] public section

/-- The entry: the frame of 80 bytes, the result at RDI. -/
def emp : Cut2 := startC 80 [(.rdi, 32)] [] 0 []

open ProverX64V3Clmul.Verifier.MultilinearStackOffsets in
sym_walk wEmp := run code (jumpTable code) [13] emp.i emp.S

theorem ckEmp : (retCk 80 2 [1] emp wEmp.S0 [(0, 0, 80), (1, 0, 32)] &&
    ([⟨1, 0, 8, .var 3⟩, ⟨1, 8, 8, .lit 8⟩, ⟨1, 16, 8, .var 3⟩, ⟨1, 24, 8, .lit 0⟩] : List Write).all
      (wordOk [] [] emp.toCut emp.toCut wEmp.S0)) = true := by
  decide +kernel

/-- `stack_offsets`' precondition: its contract's, or that of a call with no sizes, whose pointer is free. -/
def SoPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sizes : List Nat) (m : MachineData) : Prop :=
  StackOffsetsPre rt S σ sizes m ∨
    sizes = [] ∧ RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 32 ∧ reg m .rdx = 0 ∧ Regions σ m S [(reg m .rdi, 32)] ∧
      CallRule m

/-- **`stack_offsets`' contract**, its stops in `Stp`. -/
def SoTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sizes, ProverAsm.Bus.X64.Sort.SpecS Stp (Kraken.label! stackOffsetsLabel) (SoPre rt S σ sizes)
    (StackOffsetsPostK rt S σ sizes)

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sr k : Nat}

/-- **`stack_offsets` of no sizes**, from its code: the empty `Vec`, its pointer 8, and the log-size 0. -/
theorem empty_to (hp : Placed ProverX64V3Clmul.Verifier.MultilinearStackOffsets.code k) (hS : 80 ≤ S) (σ : RtState)
    (m : MachineData) (hpre : RtPre rt S σ m) (hmap : Mapped m.dmem (reg m .rdi) 32) (hdx : reg m .rdx = 0)
    (hrg : Regions σ m S [(reg m .rdi, 32)]) (hcr : CallRule m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      StackOffsetsPostK rt S σ [] m st.data) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨⟨hnw, hap⟩, hno, hgt⟩ := hrg.1 _ (List.mem_singleton_self _)
  dsimp only at hnw hap hno hgt
  have hs := hpre.1
  have hoff : ∀ a, InRange (reg m .rdi) 32 a → ¬ scratchRet m S a := fun a ha h ↦
    not_both_of_apart hnw (by
      unfold NoWrap
      rw [toNat_sub_of_le hs.1]
      have := hs.1
      have := hs.2.1
      omega) hap ha h
  have hcall : CallOk rt S σ (objAt m [(.rdi, 32)]) [] m := by
    refine ⟨hpre, hcr.2, hcr.1, ⟨σ.live, .rfl⟩, fun b hb ↦ ?_, List.pairwise_singleton _ _, fun a ⟨_, h, _⟩ ↦ nomatch h⟩
    obtain rfl := List.mem_singleton.mp hb
    refine ⟨show 0 < 32 by decide, hnw, fun a ha ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := range_offset ha
    exact ⟨hmap i hi, hno i hi, hoff _ ha, fun l hl j hj he ↦ hgt l hl j hj (he ▸ ha)⟩
  obtain ⟨r0, C⟩ := hcall.pm (F := 80) (wl := [(reg m .rdi, 32)]) hS fun b hb ↦ hb
  have hob : ObjOk (Pm.mk rt S 80 σ m [(reg m .rdi, 32)] [] r0) [(.rdi, 32)] [1] := hcall.obj fun r hr ↦ by
    rw [List.mem_singleton] at hr
    subst hr
    exact ⟨0, _, rfl, rfl, List.mem_singleton_self _⟩
  have hA : AtO (Pm.mk rt S 80 σ m [(reg m .rdi, 32)] [] r0) k 2 [1] emp (fun _ ↦ []) (fun _ _ ↦ True)
      (startG (Pm.mk rt S 80 σ m [(reg m .rdi, 32)] [] r0) []) ⟨m, Host.addrOf k⟩ :=
    AtO.start C hob (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (show 8 ≤ 80 by decide) fun _ _ ↦ trivial
  have h3 : (startG (Pm.mk rt S 80 σ m [(reg m .rdi, 32)] [] r0) [] : Nat → BitVec 64) 3 = 0 := (hA.fixed.regs .rdx).trans hdx
  have h5 : (startG (Pm.mk rt S 80 σ m [(reg m .rdi, 32)] [] r0) [] : Nat → BitVec 64) 5 = reg m .rdi := hA.fixed.regs .rdi
  generalize startG (Pm.mk rt S 80 σ m [(reg m .rdi, 32)] [] r0) [] = g at hA h3 h5
  refine At2.walk hp hA (cuts := [13]) (jt := jumpTable ProverX64V3Clmul.Verifier.MultilinearStackOffsets.code) wEmp ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc0, hpc⟩ ↦ ?_, trivial⟩
  · refine .done _ ?_
    have hck := ckEmp
    simp only [retCk, List.all_cons, List.all_nil, Bool.and_eq_true] at hck
    obtain ⟨⟨⟨hex, hr⟩, hl⟩, w0, w1, w2, w3, -⟩ := hck
    obtain ⟨-, hll⟩ := Bool.and_eq_true_iff.mp (List.all_append.symm.trans hl)
    have hw := hex
    simp only [exitOk, Bool.and_eq_true] at hw
    have H := hA.leaf C hr hll hw.2 hm (C.held (P := fun _ ↦ True) fun _ _ ↦ trivial)
    obtain ⟨a1, a2, a3⟩ := hA.fixed.exit hm hpc hex
    have h1 : (emp.regions g)[1]? = some (reg m .rdi, 32) := congrArg (fun a ↦ some (a, 32)) h5
    have u0 := leafWord (st := ⟨m, Host.addrOf k⟩) hm w0 h1
    have u1 := leafWord (st := ⟨m, Host.addrOf k⟩) hm w1 h1
    have u2 := leafWord (st := ⟨m, Host.addrOf k⟩) hm w2 h1
    have u3 := leafWord (st := ⟨m, Host.addrOf k⟩) hm w3 h1
    rw [show (Sym.var 3).eval (emp.envAt k g m) = g 3 from rfl, h3] at u0 u2
    rw [show ∀ a : BitVec 64, off a 0 = a from BitVec.add_zero] at u0
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := H.frame
    have hnil : ∀ {a}, ¬ InRegions ([] : List Blk) a := inRegions_nil
    unfold StackOffsetsPostK
    rw [stackOffsetsRs_nil]
    refine ⟨a1, a2, σ, 8#64, ⟨⟨a3, fun p hp ↦ f1 p fun h ↦ hp (h.imp id hnil)⟩, f2, f3, fun a h ↦ f4 a fun h' ↦ h ?_,
      fun a h ↦ .inl h, f6, f7⟩, fun a h ↦ .inl h, ⟨⟨0, u0, u1, u2, Nat.le_refl _, by decide, by decide, by decide⟩,
      by unfold NoWrap; decide, fun i h ↦ absurd h (Nat.not_lt_zero i)⟩, u0, u3, .inl ⟨rfl, rfl⟩, H.df⟩
    rcases h' with h' | (h' | h') | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl (inRegions_one.mp h')))
    · exact absurd h' hnil
    · exact .inr (.inr (.inr h'))
  · exact absurd ((null_test (env := emp.envAt k g m) (.var 3) hc0.1).mp h3) (by decide)

/-- **`SoTo` from the contract's two cases.** -/
theorem soTo_of (hp : Placed ProverX64V3Clmul.Verifier.MultilinearStackOffsets.code k) (hS : 80 ≤ S)
    (h : ∀ σ sizes, ProverAsm.Bus.X64.Sort.SpecS Stp (Kraken.label! stackOffsetsLabel) (StackOffsetsPre rt S σ sizes)
      (StackOffsetsPostK rt S σ sizes)) : SoTo Stp rt S := by
  rintro σ sizes m (hpre | ⟨rfl, h1, h2, h3, h4, h5⟩)
  · exact h σ sizes m hpre
  · rw [show Kraken.label! stackOffsetsLabel = Host.addrOf k from hp.label (j := 0) rfl]
    exact (empty_to hp hS σ m h1 h2 h3 h4 h5).mono fun _ h ↦ .inl h

end

end ProverAsm.Bus.X64.LeafLayout
