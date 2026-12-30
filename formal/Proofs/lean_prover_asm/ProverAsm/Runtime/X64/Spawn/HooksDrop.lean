module

public import Bridge.ProverX64V3Clmul.Code.Runtime.SpawnHooksDrop
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.SpawnHooksDrop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Spawn.Kit
public import ProverAsm.Heavy
import all Kraken.X64.Semantics

/-!
# `SpawnHooks::drop` of a list with no hook meets its contract

The spawn loop drops an empty list only: no code of the prover registers a spawn hook. The function then stores the
`0` it read and returns.

## The walks

Regions: `0` the frame, 56 bytes below the entry's RSP and the return address; `1` the list, one word, `0`.
-/

namespace ProverAsm.Runtime.Spawn.HooksDrop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverAsm.Runtime.Topo ProverX64V3Clmul.Runtime.SpawnHooksDrop

@[expose] public section

/-- The entry. -/
def entryS : SState :=
  { init [64, 8] [(.rsp, .ptr 0 56), (.rdi, .ptr 1 0)] with known := [⟨1, 0, 8, .lit 0⟩] }

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets [] 0 entryS

public section

/-- **`SpawnHooks::drop` meets its contract**, with 56 bytes of stack. -/
theorem hooks_drop_spec [Host] {rt : Runtime} {S k : Nat} {tr : Steps} [Takes rt tr] (hp : NativeRustcX64.Placed code k)
    (hS : 56 ≤ S) : HooksDropSpecR tr rt S := by
  rintro σ0 m0 ⟨h1, h2, h3⟩
  rw [show Kraken.label! hooksDropLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have h : Fn rt S 56 σ0 [] [(reg m0 .rdi, 8)] [] m0 :=
    { ok := h1, hF := hS, wsA := List.pairwise_singleton _ _, rs := fun _ h ↦ (nomatch h),
      wr := fun _ _ _ h ↦ (nomatch h),
      ws := fun w hw ↦ by
        rw [List.mem_singleton] at hw
        subst hw
        exact ⟨h2, Nat.zero_lt_succ _, offBlks_nil⟩ }
  have hm0 : Match (env 56 [(reg m0 .rdi, 8)] [] [] m0 (fun _ ↦ 0) 0 m0) entryS m0 :=
    cut_match (sizes := [64, 8]) (regs := [(.rsp, .ptr 0 56), (.rdi, .ptr 1 0)]) (labs := []) (bounds := [])
      (aliases := []) (known := [⟨1, 0, 8, .lit 0⟩]) (ro := []) rfl ⟨rfl, rfl, trivial⟩
      ⟨(frm_top 56 m0).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
      ⟨⟨reg m0 .rdi, 0#64, rfl, rfl, at0 h3⟩, trivial⟩
  refine h.step hp (Body.start h.pre (R := σ0.live) (List.Perm.refl _)) wins_nil wEntry ⟨trivial, trivial⟩ rfl hm0
    [(0, 0, 56), (1, 0, 8)] ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st' hh hB _ ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  dsimp only at hm hpc
  have hpc : st'.pc =
      Int64.ofBitVec ((Sym.load 0 56 8).eval (env 56 [(reg m0 .rdi, 8)] [] [] m0 (fun _ ↦ 0) 0 m0)) := hpc
  rw [load_frm rfl h.ret_word] at hpc
  have hw := word_written hm (r := 1) (o := 0) (n := 8) (b := reg m0 .rdi) (sz := 8) rfl (by decide) (v := .lit 0)
    (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hw
  refine .done _ ⟨hpc.trans (Int64.ofBitVec_toBitVec _), ?_, h.eff hB (List.Perm.refl _) (List.Perm.refl _)
    (fun p hp ↦ inBlks_single.mp hp) (fun r hr ↦ ?_) (hm.df.trans h1.1.2.1), hw⟩
  · refine (hm.regs .rsp (.ptr 0 64) rfl).trans ?_
    show rspOf m0 - 56#64 + 64#64 = rspOf m0 + 8#64
    bv_omega
  · cases r <;> first
      | (cases hr; done)
      | exact hm.regs .rbx (.reg .rbx) rfl
      | exact hm.regs .rbp (.reg .rbp) rfl
      | exact hm.regs .r12 (.reg .r12) rfl
      | exact hm.regs .r13 (.reg .r13) rfl
      | exact hm.regs .r14 (.reg .r14) rfl
      | exact hm.regs .r15 (.reg .r15) rfl

#guard_axioms hooks_drop_spec

end

end ProverAsm.Runtime.Spawn.HooksDrop
