module

public import ProverAsm.Whir.Rec.Commit.Std

/-!
# Steps of the commitment, one after the other

- `Mid.start`, `Mid.trans`: a stretch from a state, and two stretches as one.
- `walk0`: a walk whose template reads only the frame.
- `shl_nat`, `and63_nat`: the shifts of the sizes.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit

set_option linter.unusedSectionVars false

public section

theorem shl_nat (a : Nat) {n : Nat} (hn : n < 64) : BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (a * 2 ^ n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  have h : shiftCount .W64 (BitVec.ofNat 64 n) = n := by
    revert hn
    revert n
    decide +kernel
  rw [h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem and63_nat : ∀ n < 64, BinOp.apply .and .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 63) = BitVec.ofNat 64 n := by decide +kernel

theorem nat64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem reg_nat {m : MachineData} {r : Reg64} {n : Nat} (h : (reg m r).toNat = n) : reg m r = BitVec.ofNat 64 n := by rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m m' : MachineData} {d1 : DataMem} {own1 own own' : List (BitVec 64 × Nat)} {lines' lines'' : Nat → BitVec 64 × Nat} {L L' : List (Nat × Nat)} {f f' : Nat}

/-- **A stretch starts** at a state. -/
theorem Mid.start (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) : Mid rt S σ T pool wp tb cell sc blocks ps m0 m.dmem own f σ' lines' own [] m :=
  ⟨⟨h, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ h ↦ h⟩, fun _ _ ↦ rfl⟩

/-- **Two stretches as one.** -/
theorem Mid.trans (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f σ' lines' own L m) (h' : Mid rt S σ T pool wp tb cell sc blocks ps m0 m.dmem own f' σ'' lines'' own' L' m') :
    Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f' σ'' lines'' own' (L ++ L') m' :=
  ⟨⟨h'.kept, h.frame.trans h'.frame, h.same.trans (h'.same.sub h.sub), fun b hb ↦ h'.sub b (h.sub b hb)⟩, fun q hq ↦ (h'.state q hq).trans (h.state q hq)⟩

/-- **Fewer blocks followed.** -/
theorem Mid.less (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f σ' lines' own L m) {own2 : List (BitVec 64 × Nat)} (h2 : ∀ b ∈ own2, b ∈ own1) :
    Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own2 f σ' lines' own L m := ⟨⟨h.kept, h.frame, h.same.sub h2, fun b hb ↦ h.sub b (h2 b hb)⟩, h.state⟩

/-- Two stretches that follow the same blocks. -/
theorem Mid.trans_keep (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f σ' lines' own L m) (h' : Mid rt S σ T pool wp tb cell sc blocks ps m0 m.dmem own1 f' σ'' lines'' own' L' m') :
    Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f' σ'' lines'' own' (L ++ L') m' :=
  ⟨⟨h'.kept, h.frame.trans h'.frame, h.same.trans h'.same, h'.sub⟩, fun q hq ↦ (h'.state q hq).trans (h.state q hq)⟩

/-- **A word of the frame is kept.** -/
theorem MidBase.word (h : MidBase rt S σ T pool wp tb cell sc blocks ps m0 m.dmem own f σ' lines' own' L m') {o v : Nat} (hw : FrWord m0 o v m) (hc : clear L o = true) (ho : o + 8 ≤ frN) : FrWord m0 o v m' :=
  h.frame.frWord hw hc ho

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {A : Cut2} {g : Nat → BitVec 64}

theorem reads0 (hrs : A.rs = [(17, recFrame + 16 + 8)]) (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) : Reads A recFrame 8 S m0 st.data.dmem g [] := by
  refine ⟨?_, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil, by decide⟩
  show A.rs.map (fun r ↦ (g r.1, r.2)) = _
  rw [hrs]
  simp only [List.map_cons, List.map_nil, h17]

end

end

end ProverAsm.Whir.Rec.Commit
