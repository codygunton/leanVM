module

public import ProverAsm.Whir.Rec.Weights.DenseCalls
public import ProverX64V3Clmul.Whir.Open.Nums
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Heavy

/-!
# The dense expansion of the queries: the field's reduction table (x86-64)

`red_region`: the table that the inlined products read, as a region of a walk beside held blocks.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverX64V3Clmul.Whir.Open
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- The table's address. -/
def redP [Kraken.Labels] : BitVec 64 := (Kraken.label! ".LCPI660_1").toBitVec

/-- **The table in a memory**: data memory off the stack, its two words, its alignment; it meets no held block. -/
structure RedAt [Host] (S : Nat) (m0 : MachineData) (own : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  extra : Extra S m0 m [(redP, 16)]
  w0 : WordAt m.dmem (redP + BitVec.ofNat 64 0) 8 (4709207666867968768#64).toNat
  w1 : WordAt m.dmem (redP + BitVec.ofNat 64 8) 8 (11061596826530399192#64).toNat
  align : redP.toNat % 16 = 0
  off : ∀ c ∈ own, ∀ q, InRange redP 16 q → ¬ InRange c.1 c.2 q

end

public section

theorem red_mem : (".LCPI660_1", nibbleReduceBytes) ∈ recTables ++ calleeTables := by decide +kernel

/-- A word of the table. -/
theorem red_word {d : DataMem} {p w : BitVec 64} {o : Nat} (hb : BytesAt d p nibbleReduceBytes) (h : ∀ i < 8, o + i < 16 ∧ nibbleReduceBytes.getD (o + i) 0 = UInt8.ofNat (w.toNat / 256 ^ i)) :
    WordAt d (p + BitVec.ofNat 64 o) 8 w.toNat := by
  refine wordAt_of_digits (Nat.lt_of_lt_of_le w.isLt (by decide)) fun i hi ↦ ?_
  have h1 := h i hi
  have h2 := hb (o + i) h1.1
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h2]
  exact congrArg some ((List.getD_eq_getElem _ _ (show o + i < nibbleReduceBytes.length from h1.1)).symm.trans h1.2)

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {f : Nat}

theorem red_region (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hk : CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m)
    (hf : 8 ≤ f) (hS : f ≤ S) : RedAt S m0 own m := by
  have H := home_of hE hI htb
  have Ro := ro_of hE hI
  have hsub : ∀ r ∈ tableRegions [(".LCPI660_1", nibbleReduceBytes)], r ∈ readOnly := fun r hr ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    obtain rfl := List.mem_singleton.mp ht
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, red_mem, rfl⟩))
  have R := Ro.sub hsub
  have ht0 := hE.pre.2.2.2.2.1.2.2.1 _ red_mem
  have hT0 : TablesAt m0 S [(".LCPI660_1", nibbleReduceBytes)] := fun t ht ↦ by
    obtain rfl := List.mem_singleton.mp ht
    exact ht0
  obtain ⟨⟨hb, ha⟩, hm, hw, -⟩ := R.tablesAt H hk (Sr := 0) hf (by omega) hT0 _ List.mem_cons_self
  have hin : ∀ q, InRange redP 16 q → InRegions (tableRegions [(".LCPI660_1", nibbleReduceBytes)]) q := fun q hq ↦ ⟨_, List.mem_cons_self, hq⟩
  have hb : BytesAt m.dmem redP nibbleReduceBytes := hb
  refine ⟨⟨fun r hr ↦ ?_, fun r hr q hq ↦ ?_, List.pairwise_singleton _ _⟩, red_word hb (o := 0) (by decide +kernel), red_word hb (o := 8) (by decide +kernel), ha, fun c hc q hq h ↦ (ro_region H R hk hf (n := 0) (by omega) (hin q hq)).2.2.2 ⟨c, hc, h⟩⟩
  · obtain rfl := List.mem_singleton.mp hr
    exact ⟨hm, hw, Nat.succ_pos 15⟩
  · obtain rfl := List.mem_singleton.mp hr
    exact (R.now H hk (hin q hq)).2.2.2.2.2

/-- The table beside parts of held blocks. -/
theorem RedAt.cons (h : RedAt S m0 own m) {es : List (BitVec 64 × Nat)} (hes : Extra S m0 m es) (hin : ∀ r ∈ es, ∃ c ∈ own, ∀ q, InRange r.1 r.2 q → InRange c.1 c.2 q) : Extra S m0 m (es ++ [(redP, 16)]) :=
  ⟨fun r hr ↦ (List.mem_append.mp hr).elim (hes.map r) (h.extra.map r), fun r hr ↦ (List.mem_append.mp hr).elim (hes.stk r) (h.extra.stk r), List.pairwise_append.mpr ⟨hes.apart, h.extra.apart, fun r hr r' hr' ↦ by
    obtain rfl := List.mem_singleton.mp hr'
    obtain ⟨c, hc, hq⟩ := hin r hr
    have h1 := hes.map r hr
    have h2 := h.extra.map _ List.mem_cons_self
    exact Fragment.apart_of_disjoint h1.2.2 h2.2.2 h1.2.1 h2.2.1 fun q hq1 hq2 ↦ h.off c hc q hq2 (hq q hq1)⟩⟩

/-- The table's alignment, as a walk asks for it. -/
theorem red_bound {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {k i : Nat} (h : (A.envAt k g d).base i = redP) (hr : RedAt S m0 own m) : ((alignFactAt i 0 16).1.eval (A.envAt k g d)).toNat < 1 := by
  show (BinOp.apply .and .W64 ((A.envAt k g d).base i + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
  rw [h, ofInt0, and_15, hr.align]
  decide

end

end ProverAsm.Whir.Rec.Weights
