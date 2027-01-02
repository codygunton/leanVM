module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.RowsState

/-!
# The rows on the machine (x86-64): what its walks start from

The definitions and facts of `RowStage` that do not mention its walks, so that the modules after it need
not wait for them.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverAsm.Runtime hiding Conf Placed
open ProverAsm.Runtime.X64 (Conf)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
open ProverAsm.Model.KeccakGkr.Callees

@[expose] public section

/-- **The first `n` rows in memory.** -/
def RowsAt (L : Lay) (R : ℕ → Part) (n : Nat) (d : DataMem) : Prop := ∀ r < n, ∀ i < 24, L.w d 2 (192 * r + 8 * i) = BitVec.ofNat 64 (R r i)

/-- The frame's words that the digits' loop reads. -/
def digW (L : Lay) (fo oa sa : BitVec 64) : List (Nat × BitVec 64) :=
  [(8, fo), (248, oa), (256, 1#64), (264, 1#64), (272, sa), (280, L.rows), (288, 24#64), (672, L.rows)]

/-- The ranges of the frame that the digits' loop writes, and the rows. -/
def flDig : List (Nat × Nat) := (448, 456) :: (480, 488) :: (1280, 4352) :: (7648, 10720) :: flFold
def limDig : List (Nat × Nat × Nat) := frl flDig ++ [(2, 0, rowsBytes)]

/-- The registers at a digit's start. -/
structure DigH (L : Lay) (oa sa rb : BitVec 64) (dg : Nat) (m : MachineData) : Prop where
  rbp : reg m .rbp = rb
  r12 : reg m .r12 = L.pl
  r13 : reg m .r13 = L.pl
  r14 : reg m .r14 = BitVec.ofNat 64 1
  rbx : reg m .rbx = oa + BitVec.ofNat 64 (3200 * dg)
  rax : reg m .rax = BitVec.ofNat 64 dg
  rdx : reg m .rdx = sa
  rsi : reg m .rsi = L.rows

end

public section

theorem limDig_ok : LimOk limDig := by
  intro p hp
  simp only [limDig, frl, flDig, flFold, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact ⟨by decide, by decide⟩

section
variable [Host] {L : Lay} {S' k : Nat} {C : Conf} {d0 : DataMem} {oa sa rb fo : BitVec 64} {ord st : ℕ → ℕ → ℕ}

omit [Host] in
theorem digW_avoids : avoids flDig ((digW L fo oa sa).map Prod.fst) = true := by show avoids flDig [8, 248, 256, 264, 272, 280, 288, 672] = true; decide

/-- A word of a region that the body only reads. -/
theorem Rg.ld {T : Tp} {rs : List Rk} {ret a v : BitVec 64} {m : MachineData} {r o n : Nat} (hx : (T.rks rs)[r]? = some (.fx a n)) (h : Rg L S' C d0 a n) (hl : Live L S' d0 m.dmem)
    (ho : o + 8 ≤ n) (hv : wordAt d0 (a + BitVec.ofNat 64 o) = v) : (Sym.load r o 8).eval (T.env L rs m ret) = v :=
  (env_load hx).trans ((h.wd hl ho).trans hv)

/-- **The pointers that the rows' code follows**: the slot's vectors, the closure's words, the groups. -/
structure Ptr1 (L : Lay) (S' : Nat) (C : Conf) (d0 : DataMem) (sl fo gr oa sa : BitVec 64) : Prop where
  rSl : Rg L S' C d0 sl 72
  rFo : Rg L S' C d0 fo 24
  rGr : Rg L S' C d0 gr 48
  rowsP : wordAt d0 (sl + BitVec.ofNat 64 32) = L.rows
  rowsL : wordAt d0 (sl + BitVec.ofNat 64 40) = BitVec.ofNat 64 1
  grP : wordAt d0 (fo + BitVec.ofNat 64 8) = gr
  ordP : wordAt d0 (gr + BitVec.ofNat 64 8) = oa
  ordL : wordAt d0 (gr + BitVec.ofNat 64 16) = BitVec.ofNat 64 24
  stP : wordAt d0 (gr + BitVec.ofNat 64 32) = sa
  stL : wordAt d0 (gr + BitVec.ofNat 64 40) = BitVec.ofNat 64 24

/-- What the rows' code writes. -/
@[expose] def flRows : List (Nat × Nat) := (248, 296) :: (672, 704) :: flDig
@[expose] def limRows : List (Nat × Nat × Nat) := frl flRows ++ [(2, 0, rowsBytes)]

omit [Host] in
theorem limRows_ok : LimOk limRows := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨by decide, by decide⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨by decide, by decide⟩
  · exact limDig_ok p hp

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
