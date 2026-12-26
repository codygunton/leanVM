module

public import Bridge.ProverAsm.StatementX64.BinaryX64
public meta import Bridge.Elf.ElfWitness
import Std.Data.HashSet.Basic

/-!
# Efficient evidence for `StopsApart` (untrusted)

`stopsApartB`: a checked Bool for `ProverAsm.Statement.X64.StopsApart`, by ONE pass over the sorted
sections with the running directive index (no `prog[j]?` lookups, no section search per directive): the
stop addresses go into a hash set from the label map; each callable label's address is looked up once;
each in-section directive at a stop address is recorded with its section, and every such directive must lie
in the section of every stop label at its address. MISSING: `stopsApartB_sound` (`stopsApartB proverStops
proverCallables secs Host.addrOf Kraken.Labels.label? = true → StopsApart secs`, for the host built from
`secs`, where `label! l = Host.addrOf j` for the directive `j` of `.label l`).
-/

namespace ProverAsm.Linked

open NativeRustc NativeRustc.ElfWitness NativeRustcX64

public section

/-- `StopsApart`'s check over `secs`, with the directive addresses `addr` (global flat index) and the label
map `labelAddr`. -/
def stopsApartB (stops callables : List Label) (secs : List (FlatSec Instr ConstExpr))
    (addr : Nat → Int64) (labelAddr : Label → Option Int64) : Bool :=
  let stopAt : Std.HashSet Int64 :=
    stops.foldl (fun m s ↦ match labelAddr s with | some a => m.insert a | none => m) {}
  let callablesApart := callables.all fun l ↦
    stops.contains l || match labelAddr l with | some a => !stopAt.contains a | none => true
  -- one pass: the sections of the stop labels at each stop address, and the other directives there
  let step := fun (acc : Nat × Nat × Std.HashMap Int64 (List Nat) × List (Int64 × Nat))
      (sec : FlatSec Instr ConstExpr) ↦
    let (t, k₀, own, occ) := acc
    let (own, occ) := sec.prog.zipIdx.foldl (fun (own, occ) (d, i) ↦
      let a := addr (k₀ + i)
      if stopAt.contains a then
        match d with
        | .label l =>
          if stops.contains l then (own.insert a (t :: own.getD a []), occ) else (own, (a, t) :: occ)
        | _ => (own, (a, t) :: occ)
      else (own, occ)) (own, occ)
    (t + 1, k₀ + sec.prog.length + 1, own, occ)
  let (_, _, own, occ) := secs.foldl step (0, 0, {}, [])
  callablesApart && occ.all fun (a, t) ↦ (own.getD a []).all (· == t)

end

-- Adjacent sections: a trailing stop label `s` at 0x11, the next section's label and code at 0x11:
-- rejected.
#guard stopsApartB ["s"] []
    [{ vaddr := 0x10, prog := [.label "a", .byteArray ⟨#[0x90]⟩, .label "s"], dirSizes := [1, 1, 1],
       byteLen := 1 },
     { vaddr := 0x11, prog := [.label "b", .byteArray ⟨#[0xc3]⟩], dirSizes := [1, 1], byteLen := 1 }]
    (fun k ↦ (#[0x10, 0x10, 0x11, 0x11, 0x11, 0x11] : Array Int64).getD k 0)
    (fun l ↦ if l = "s" then some 0x11 else none) == false

-- A stop label `s`, a local label of its own section at its offset, then its code: accepted.
#guard stopsApartB ["s"] []
    [{ vaddr := 0x10, prog := [.label "s", .label ".Lx", .byteArray ⟨#[0xc3]⟩], dirSizes := [1, 1, 1],
       byteLen := 1 }]
    (fun k ↦ (#[0x10, 0x10, 0x10] : Array Int64).getD k 0)
    (fun l ↦ if l = "s" then some 0x10 else none) == true

-- A callable `malloc` aliasing the stop `s` in the same section: rejected.
#guard stopsApartB ["s"] ["malloc"]
    [{ vaddr := 0x10, prog := [.label "s", .label "malloc", .byteArray ⟨#[0xc3]⟩], dirSizes := [1, 1, 1],
       byteLen := 1 }]
    (fun k ↦ (#[0x10, 0x10, 0x10] : Array Int64).getD k 0)
    (fun l ↦ if l = "s" ∨ l = "malloc" then some 0x10 else none) == false

end ProverAsm.Linked
