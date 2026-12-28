module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Push
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.Node

/-!
# The climb's kit

- `fresh_in`: a new region inside a block the function holds, at a cut whose regions past the base
  ones lie in its other blocks, is fresh.
- `ent_addr`: the key's entry's address as the code computes it (`entS`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.ProgramNew.Coll (BaseOk apart_base apart_sub baseRs_pos)

set_option Elab.async false

@[expose] public section

variable {Tb : Prop}

/-- `24 x` as the code computes it, `(x + 2 x) 8`. -/
theorem mul24 (x : BitVec 64) : (x + x * 2) * 8 = BitVec.ofNat 64 (24 * x.toNat) := by
  have h1 : (x + x * 2) * 8 = x * 24#64 := by
    rw [BitVec.add_mul, BitVec.mul_assoc, ← BitVec.mul_add]
    rfl
  rw [h1, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact BitVec.mul_comm _ _

/-- **The key's entry's address**: node `a`, index `x`. -/
theorem ent_addr (a x : BitVec 64) :
    a + (x + x * 2) * 8 + 96#64 = a + BitVec.ofNat 64 (96 + 24 * x.toNat) := by
  rw [mul24, BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 (24 * x.toNat))]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8}
  {prog : List ProverAsm.Model.Execute.Op} {hints : List (Nat × List ProverAsm.Model.Execute.RHint)}
  {cbl : List HeapBlock} {m0 : MachineData} {k : Nat} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A new region inside a block the function holds** (region `p`, born, the cut's last) is
fresh, the cut's regions from `11` to `p` in other blocks it holds. -/
theorem fresh_in (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : BaseOk c = true) {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} (h11 : 11 ≤ p) (hlen : B.rs.length = p + 1)
    (hborn : p ∈ B.born) (hbase : ∀ j < 11, (B.regions g')[j]? = (c.regions g)[j]?)
    {nb : List HeapBlock} (hrt : RtIn Tb rt σ0 m0 nb st.data) {x : HeapBlock} (hx : x ∈ nb) {o n : Nat}
    (hon : o + n ≤ x.2) (hn : 0 < n) (hp : (B.regions g')[p]? = some (x.1 + BitVec.ofNat 64 o, n))
    (hmid : ∀ q b m, 11 ≤ q → q < p → (B.regions g')[q]? = some (b, m) →
      ∃ y ∈ nb, y ≠ x ∧ ∃ o', o' + m ≤ y.2 ∧ b = y.1 + BitVec.ofNat 64 o')
    {d' : MachineData} (hk : Kept st.data.dmem d'.dmem) : Fresh2 m0 d' (Out σ0 S m0) B g' p := by
  have hrt0 := hrt
  obtain ⟨-, σ, hrt', -, -, -, how, -, -⟩ := hrt0
  have hl := (how.2 x hx).2.1
  obtain ⟨hmap, hnw, -, -, -, hlt⟩ := hrt'.2.1.1.2.2 x hl
  have hxo : (x.1 + BitVec.ofNat 64 o).toNat = x.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  intro r hr b n' hb
  have hrp : r = p := by
    have := regions_lt (B := B.toCut) (g' := g') hb
    omega
  subst hrp
  rw [hp, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨fun i hi => hk _ (by rw [Repr.addr_add]; exact hmap _ (by omega)),
    by unfold NoWrap; rw [hxo]; unfold NoWrap at hnw; omega, fun r2 b2 n2 hne hb2 _ => ?_,
    fun h => absurd hborn h, fun _ i hi => ?_⟩
  · have hr2 : r2 < r := by
      have := regions_lt (B := B.toCut) (g' := g') hb2
      omega
    rcases Nat.lt_or_ge r2 11 with hb11 | hb11
    · rw [hbase r2 hb11] at hb2
      have hnw2 := hA.wf.noWrap r2 b2 n2 hb2
      have h0 : 0 < n2 := by
        simp only [BaseOk, Bool.and_eq_true, beq_iff_eq] at hc
        have hrs' : c.rs[r2]? = baseRs[r2]? := by rw [← hc.1, List.getElem?_take_of_lt hb11]
        replace hb2 : (c.regions g)[r2]? = some (b2, n2) := hb2
        rw [Cut.regions_get, hrs'] at hb2
        revert hb2
        generalize hq : baseRs[r2]? = q
        intro hb2
        cases q with
        | none => cases hb2
        | some q =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
          rw [← hb2.2]
          exact baseRs_pos r2 hb11 q hq
      exact apart_sub (apart_base hpre hS hA hc hrt hx hb11 hb2 hnw2 h0) hon hlt
    · obtain ⟨y, hy, hyx, o', ho', rfl⟩ := hmid r2 b2 n2 hb11 hr2 hb2
      have hyl := (how.2 y hy).2.1
      have hylt := (hrt'.2.1.1.2.2 y hyl).2.2.2.2.2
      have hap := ProverAsm.Bus.X64.BTree.apart_of_mem hrt'.2.1.1.2.1 hl hyl (Ne.symm hyx)
      have h1 := apart_sub hap hon hlt
      exact ProverAsm.Bus.X64.BTree.apart_symm
        (apart_sub (ProverAsm.Bus.X64.BTree.apart_symm h1) ho' hylt)
  · rw [Repr.addr_add]
    rcases (how.2 x hx).2.2 (o + i) (by omega) with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
