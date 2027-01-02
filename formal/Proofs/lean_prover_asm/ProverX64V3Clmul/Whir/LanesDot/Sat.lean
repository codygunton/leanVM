module

public import ProverX64V3Clmul.Whir.LanesDot.Contract
public import ProverX64V3Clmul.Whir.RoundMsg.Sat
import all ProverX64V3Clmul.Whir.RoundMsg.Sat

/-!
# `dot`'s premises hold together

`dot_sat`: one host with the code of `dot` and one machine in which `DotPre` holds, two zero elements in each slice. The host and the memory are made up (those of
`RoundMsg.Sat`).
-/

namespace ProverX64V3Clmul.Whir.LanesDot.Sat

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.FieldE
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.ImageWindows
open ProverX64V3Clmul.Whir.RoundMsg.Sat (mem holds zeros F0 z symOf apart_of)

set_option maxRecDepth 100000

@[expose] public section

theorem okD : fnOk (symOf WhirLanesDot.code) ".LWhirLanesDot" 1000003 8192 WhirLanesDot.code = true := by decide +kernel

def fnD : Fn := ⟨symOf WhirLanesDot.code, ".LWhirLanesDot", 1000003, 8192, _, okD⟩

theorem bytes_ok : bytes (joined [fnD]) ≤ ProverAsm.Witness.PlaceHost.dataAt := Nat.le_trans (joined_bytes [fnD]) (by decide +kernel)
theorem own_ok : (([fnD] : List Fn).flatMap (·.own)).Nodup := by decide +kernel

@[instance_reducible] def host : Host := placeHost [fnD] [] bytes_ok (Nat.zero_le _)

/-- A machine at `dot`'s entry. -/
def mach : MachineData := { regs := { rsp := 0x2010398, rdi := 0x2000800, rsi := 0x2000500, rdx := 2, rcx := 0x2000600, r8 := 2 }, dmem := mem, fsBase := 0 }

def args : DotAt := ⟨0x2000500, 0x2000600, 2, 0x2000800⟩

end

section
attribute [local instance] host

theorem pre1 : DotPre args F0 F0 mach := by
  have hR : ∀ q, args.R q → InRegions [((0x2000500 : BitVec 64), 48), (0x2000600, 48)] q := fun q hq ↦
    hq.elim (fun h ↦ ⟨_, List.mem_cons_self, h⟩) fun h ↦ ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
  have hS : ∀ q, scratchRet mach dotStack q → InRegions [((0x2010330 : BitVec 64), 112)] q := fun q hq ↦ ⟨_, List.mem_cons_self, hq⟩
  have hO : ∀ q, InRange args.out 48 q → InRegions [((0x2000800 : BitVec 64), 48)] q := fun q hq ↦ ⟨_, List.mem_cons_self, hq⟩
  exact {
    rdi := rfl, rsi := rfl, rdx := rfl, rcx := rfl, r8 := rfl
    stack := ⟨by decide, by decide, fun i hi ↦ by
      have hi : i < 112 := hi
      have := holds (e := (0x2010000, 928, z 928)) (by decide +kernel) (816 + i) (by show 816 + i < 928; omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
      exact Option.isSome_iff_exists.mpr ⟨_, this⟩⟩
    rule := ⟨by decide, rfl⟩
    a := zeros (by decide +kernel), p := zeros (by decide +kernel)
    aEnd := by unfold NoWrap; decide
    pEnd := by unfold NoWrap; decide
    size := by decide
    out := ⟨fun i hi ↦ by
      have hi : i < 48 := hi
      exact Option.isSome_iff_exists.mpr ⟨_, holds (e := (0x2000800, 96, z 96)) (by decide +kernel) i (by show i < 96; omega)⟩, by unfold NoWrap; decide⟩
    outApart := fun q hq ↦ ⟨fun h ↦ apart_of (by decide +kernel) (hO q hq) (hR q h), fun h ↦ apart_of (by decide +kernel) (hO q hq) (hS q h)⟩
    readApart := fun q hq h ↦ apart_of (by decide +kernel) (hR q hq) (hS q h) }

end

public section

/-- **The premises hold together**: one host with the code of `dot`, and a machine at its entry. -/
theorem dot_sat : ∃ (h : Host) (k : Nat) (A : DotAt) (F G : ℕ → F192) (m : MachineData), @Placed h WhirLanesDot.code k ∧ @DotPre A F G m := by
  obtain ⟨k, hk⟩ := place_placed bytes_ok (Nat.zero_le _) own_ok (L := []) (fun _ h ↦ by cases h) (f := fnD) (by simp)
  exact ⟨host, k, args, F0, F0, mach, hk, pre1⟩

#guard_axioms dot_sat

end

end ProverX64V3Clmul.Whir.LanesDot.Sat
