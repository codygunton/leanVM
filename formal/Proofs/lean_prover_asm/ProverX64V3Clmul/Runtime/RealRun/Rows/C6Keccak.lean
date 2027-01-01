module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C6Walks
public import ProverX64V3Clmul.Runtime.RealRun.Transcript

/-!
# The places inside KECCAK's two handlers that C6.16's order names

The first arrival at each place after the handler's entry, on the same thread. The row has no theorem: it is there for its stops, and says of each that the direction flag is clear, and of the two entries that the lanes' `Vec` is there.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverX64V3Clmul.Execute

@[expose] public section

namespace C6Keccak

/-- A directive of the handler, after its entry `e`. -/
def inHandler (name e : String) (F : List Directive) (k : Nat) : StopReq := { C6Walks.first name F k with after := some e, sameThread := true }

/-- The call of `keccak_input`, the rounds' loop, past the base's check, the unplaced put's loop, the call of `place_value`, the placed put's loop, the row's end. -/
def stops : List StopReq :=
  [C6Walks.first "walk_mem" ExecuteMem.code 3497] ++ [4164, 4303, 5750, 5940, 6395, 6411, 6631].map (inHandler "walk_mem" "walk_mem@3497" ExecuteMem.code) ++
    [C6Walks.first "walk_segment" SegmentsSegment.code 4689] ++ [5696, 5836, 6768, 7336, 7928, 7965, 8256].map (inHandler "walk_segment" "walk_segment@4689" SegmentsSegment.code)

/-- At an entry, RSP the frame, the lanes' `Vec` whose address is at `o(%rsp)`: its header, and its lanes' bytes. -/
def lanesB (o : Nat) (s : Stop) : Bool :=
  let a := BitVec.ofNat 64 (wordVal s (s.reg .rsp + BitVec.ofNat 64 o) 8)
  vecHdrAtB s a (hdrOf s a) (lenOf s a) && mappedAtB s (hdrOf s a).ptr (200 * lenOf s a)

end C6Keccak

def rowC6Keccak : Row :=
  { id := "test:c6Keccak", thm := "none", stops := C6Keccak.stops, premises := (C6Keccak.stops.map fun q ↦ atStop q.id s!"+ {q.id}: DF is clear" dfB fun _ ↦ "DF is set") ++
      [("walk_mem@3497", 1424), ("walk_segment@4689", 1328)].map fun (i, o) ↦ atStop i s!"+ {i}: the lanes' Vec" (C6Keccak.lanesB o) fun _ ↦ "no lanes' Vec" }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
