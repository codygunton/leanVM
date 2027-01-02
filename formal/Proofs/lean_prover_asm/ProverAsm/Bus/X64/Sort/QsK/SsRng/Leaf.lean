module

public import ProverAsm.Bus.X64.Sort.QsK.SsRng.Born
public import ProverAsm.Bus.X64.Sort.QsK.SsIns

/-!
# `quicksort<Range<usize>>`'s small sort: a leaf in the frame's top

The frame's top's RSP, `32` below the scratch (`rs_el`, `ev_spAdd`); the code's compare of two ranges' starts as the
key order (`cmpR`, `cmpL`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsRng

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.QsK.Ss
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-- The frame's top's RSP, `32` below the scratch: element `j` of the scratch is `16 (j + 2)` past it. -/
theorem rs_el (m0 : MachineData) (j : Nat) :
    rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 (-808) + BitVec.ofNat 64 (16 * (j + 2)) = el (sp m0) j := by
  rw [show 16 * (j + 2) = 32 + 16 * j by omega, ← addr_add, BitVec.add_assoc (rspOf m0 - BitVec.ofNat 64 48),
    show BitVec.ofInt 64 (-808) + BitVec.ofNat 64 32 = BitVec.ofInt 64 (-776) by decide, sp_eq]

/-- A sum `16` less. -/
theorem sub16 (x : BitVec 64) (j : Nat) :
    x + BitVec.ofNat 64 (16 * (j + 1)) + BitVec.ofInt 64 (-16) = x + BitVec.ofNat 64 (16 * j) := by
  rw [Nat.mul_succ, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc _ (BitVec.ofNat 64 16),
    show BitVec.ofNat 64 16 + BitVec.ofInt 64 (-16) = 0#64 by decide, BitVec.add_zero]

/-- `32` more, `16` past the next. -/
theorem add32 (x : BitVec 64) (j : Nat) :
    BitVec.ofNat 64 32 + (x + BitVec.ofNat 64 (16 * j)) = x + BitVec.ofNat 64 (16 * (j + 1)) + BitVec.ofInt 64 16 := by
  rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 32), BitVec.add_assoc, BitVec.add_assoc,
    BitVec.add_assoc, show BitVec.ofNat 64 16 + BitVec.ofInt 64 16 = BitVec.ofNat 64 32 by decide]

/-- `32` more, from `16` less. -/
theorem add32m (x a : BitVec 64) :
    BitVec.ofNat 64 32 + (x + (a + BitVec.ofNat 64 (2 ^ 64 - 16))) = x + a + BitVec.ofInt 64 16 := by
  rw [BitVec.add_comm (BitVec.ofNat 64 32), BitVec.add_assoc, BitVec.add_assoc,
    show BitVec.ofNat 64 (2 ^ 64 - 16) + BitVec.ofNat 64 32 = BitVec.ofInt 64 16 by decide]
  exact (BitVec.add_assoc _ _ _).symm

/-- In the scratch's area, by the numbers. -/
theorem inScr_of {m0 : MachineData} {b : BitVec 64} {n : Nat} (h1 : (rspOf m0).toNat - 848 ≤ b.toNat)
    (h2 : b.toNat + n ≤ (rspOf m0).toNat - 48) : InScr D m0 b n := ⟨h1, h2⟩

/-- The spill, `24` bytes from `24` below the scratch, in the scratch's area. -/
theorem spill_scr [Host] {Le : T → T → Prop} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T}
    {m0 : MachineData} (hpre : Pre Le rt S L σ xs m0) (hS : 848 ≤ S) :
    InScr D m0 (sp m0 - BitVec.ofNat 64 24) 24 := by
  obtain ⟨hS0, -⟩ := nums hpre
  have h : (sp m0 - BitVec.ofNat 64 24).toNat = (rspOf m0).toNat - 848 := by
    rw [rsp_sub (by rw [sp_toNat (by omega)]; omega), sp_toNat (by omega)]; omega
  have hD : D = 848 := rfl
  unfold InScr; rw [h, hD]; omega

section
variable [Kraken.Labels] {E : Env}

/-- The spill's words' aliases, as region `r` at the spill. -/
theorem al_spill (m0 : MachineData) {r n m : Nat} (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, n))
    (hr : E.regions[r]? = some (sp m0 - BitVec.ofNat 64 24, m)) :
    ∀ q ∈ spillA r, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [spillA, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> dsimp only <;> rw [ev_ptr h0, Env.base_eq hr, ← spill_eq]
  · exact (ofInt0 _).symm
  · rw [BitVec.add_assoc, show BitVec.ofInt 64 (-800) + BitVec.ofInt 64 8 = BitVec.ofInt 64 (-792) by decide]
  · rw [BitVec.add_assoc, show BitVec.ofInt 64 (-800) + BitVec.ofInt 64 16 = BitVec.ofInt 64 (-784) by decide]

theorem ev_spAdd {b : BitVec 64} {n : Nat} (h0 : E.regions[0]? = some (b, n)) (x : Sym) :
    (spAdd x).eval E = b + BitVec.ofInt 64 (-808) + x.eval E := by
  rw [spAdd, ev_add, rspS, ev_ptr h0]

/-- **The code's compare**, `x`'s start not below `y`'s: `y` at most `x` by the key. -/
theorem cmpR {a b : Sym} {x y : T} (hx : x.1 < 2 ^ 64) (hy : y.1 < 2 ^ 64) (ha : a.eval E = BitVec.ofNat 64 x.1)
    (hb : b.eval E = BitVec.ofNat 64 y.1) : (SBool.cmp .ult .W64 a b).not.eval E = decide (keyR y ≤ keyR x) := by
  rw [ev_not, ev_ltN ha hb hx hy]
  by_cases h : x.1 < y.1
  · simp [h, keyR]
  · simp [h, keyR]; omega

/-- The code's compare, `x`'s start below `y`'s: `x` below `y` by the key. -/
theorem cmpL {a b : Sym} {x y : T} (hx : x.1 < 2 ^ 64) (hy : y.1 < 2 ^ 64) (ha : a.eval E = BitVec.ofNat 64 x.1)
    (hb : b.eval E = BitVec.ofNat 64 y.1) : (SBool.cmp .ult .W64 a b).eval E = decide (keyR x < keyR y) :=
  ev_ltN ha hb hx hy

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsRng
