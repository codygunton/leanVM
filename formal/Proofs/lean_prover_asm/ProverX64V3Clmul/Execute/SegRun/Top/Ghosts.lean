module

public import ProverX64V3Clmul.Execute.SegRun.Top.BridgeMore
public import ProverX64V3Clmul.Execute.SegRun.WordMove

/-!
# `segments::run`'s cuts (x86-64): the templates' shared ghosts, built

A part enters its first template from a cut (`at2_of_base`) with ghosts that meet `BaseG`.
`baseGhosts c it own` are such ghosts: 0 to 17 the entry's (`fixedG`), 18 to 24 the label regions'
bases, 40 to 43 the plan's words `8`, `16`, `40`, `32` at the entry, 44 `IN_TASK`'s address `it`,
every other one `own`'s (a template's own ghosts, from 45 on: `baseGhosts_own`).
`baseG_baseGhosts`: they meet `BaseG`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- **The templates' shared ghosts** at the call `c`, `IN_TASK` at `it`, the template's own ghosts
`own`. -/
def baseGhosts [Kraken.Labels] (c : Ctx) (it : BitVec 64) (own : Nat → BitVec 64) (j : Nat) :
    BitVec 64 :=
  if j < 18 then fixedG c.m0 Serial.frameSize j
  else if j = 18 then gotAddr "malloc"
  else if j = 19 then gotAddr "free"
  else if j = 20 then gotAddr "calloc"
  else if j = 21 then gotAddr "bcmp"
  else if j = 22 then addrOf Serial.lcpi0
  else if j = 23 then addrOf Serial.lcpi1
  else if j = 24 then addrOf ProverAsm.Runtime.topologyLabel
  else if j = 40 then BitVec.ofNat 64 (wordOf c.m0.dmem (c.pl + 8#64) 8)
  else if j = 41 then BitVec.ofNat 64 (wordOf c.m0.dmem (c.pl + 16#64) 8)
  else if j = 42 then BitVec.ofNat 64 (wordOf c.m0.dmem (c.pl + 40#64) 8)
  else if j = 43 then BitVec.ofNat 64 (wordOf c.m0.dmem (c.pl + 32#64) 8)
  else if j = 44 then it
  else own j

end

public section

variable [Kraken.Labels] {c : Ctx} {it : BitVec 64} {own : Nat → BitVec 64}

/-- The entry's ghosts, below 18. -/
theorem baseGhosts_low {j : Nat} (hj : j < 18) :
    baseGhosts c it own j = fixedG c.m0 Serial.frameSize j := by
  simp only [baseGhosts, hj, ↓reduceIte]

/-- **A template's own ghosts**, from 45 on, are `own`'s. -/
theorem baseGhosts_own {j : Nat} (hj : 45 ≤ j) : baseGhosts c it own j = own j := by
  have h0 : ¬ j < 18 := by omega
  have h18 : j ≠ 18 := by omega
  have h19 : j ≠ 19 := by omega
  have h20 : j ≠ 20 := by omega
  have h21 : j ≠ 21 := by omega
  have h22 : j ≠ 22 := by omega
  have h23 : j ≠ 23 := by omega
  have h24 : j ≠ 24 := by omega
  have h40 : j ≠ 40 := by omega
  have h41 : j ≠ 41 := by omega
  have h42 : j ≠ 42 := by omega
  have h43 : j ≠ 43 := by omega
  have h44 : j ≠ 44 := by omega
  simp only [baseGhosts, h0, h18, h19, h20, h21, h22, h23, h24, h40, h41, h42, h43, h44,
    ↓reduceIte]

omit [Kraken.Labels] in
/-- An 8-byte word, as a `BitVec 64` and back. -/
theorem toNat_ofNat_wordOf8 (d : DataMem) (a : BitVec 64) :
    (BitVec.ofNat 64 (wordOf d a 8)).toNat = wordOf d a 8 := by
  have h : wordOf d a 8 < 2 ^ 64 := (wordOf_lt_pow d a 8).trans_eq (by norm_num)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

end

public section

variable [Host]

/-- **The shared ghosts meet `BaseG`.** -/
theorem baseG_baseGhosts (c : Ctx) (it : BitVec 64) (own : Nat → BitVec 64) :
    BaseG c it (baseGhosts c it own) := by
  have hf : Fixed c.m0 Serial.frameSize (fixedG c.m0 Serial.frameSize) :=
    ⟨fixedG_reg c.m0 Serial.frameSize, rfl, BitVec.sub_add_cancel _ _⟩
  have hw : ∀ (j : Nat) (a : BitVec 64), baseGhosts c it own j = BitVec.ofNat 64 (wordOf c.m0.dmem a 8) →
      (baseGhosts c it own j).toNat = wordOf c.m0.dmem a 8 := fun _ _ h ↦ by
    rw [h]; exact toNat_ofNat_wordOf8 _ _
  exact ⟨hf.of_low fun j hj ↦ baseGhosts_low hj, by simp [baseGhosts], by simp [baseGhosts],
    by simp [baseGhosts], by simp [baseGhosts], by simp [baseGhosts], by simp [baseGhosts],
    by simp [baseGhosts], hw 40 _ (by simp [baseGhosts]), hw 41 _ (by simp [baseGhosts]),
    hw 42 _ (by simp [baseGhosts]), hw 43 _ (by simp [baseGhosts]), by simp [baseGhosts]⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top
