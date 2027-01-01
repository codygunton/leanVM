module

public import ProverAsm.Commit.X64.Keep.SegBack
public import ProverAsm.Commit.X64.Absorb.ALd
import ProverAsm.Heavy

/-!
# `absorb` after its load of the `Once` word, from any memory

`back_here` takes `absorb` to `cO` from the cut after a whole call of `Once::call` (`Absorb.InitBack`). When the call is
split, no such cut exists: other claims move at the load, at the call and in the closure. The load's cut `cLd` has the
same registers, frame words and block facts as `cO`, so this module takes them from there:

- `atO_of_load`: `absorb` is at `cO` (`AtO`) in a memory that has `absorb`'s frame as at the load, but for the 8 bytes
  of a call's return address, `memcpy`'s GOT slot as at the load, and the header as data memory. The registers are those
  at the load. It holds after `initialize`'s return (`OnceInit.back_ret` from `Published`). It also gives the state
  after a load of `0`, which goes to `c13`;
- `tail_back`, `tail_found`: from there to the claim's `xchgb` (`cX`), or a panic, from `cO` and from `c13`. The premise
  is `absorb`'s precondition in the memory there, for a builder that holds its flags.

Not here: that precondition. It needs what the job knows of the published flags.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PO PX fsz)
open ProverAsm.Commit.X64.Finish (AtF)
open ProverAsm.Bus.X64.Coarsen (usize_known)

@[expose] public section

/-- `cO`'s words: the frame's, none in the 8 bytes below RSP, and `memcpy`'s GOT slot. -/
theorem cO_words_call : ∀ w ∈ Absorb.cO.words,
    (w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ fsz + 8) ∨ (w.r = 2 ∧ w.off + w.n ≤ 8) := by
  decide +kernel

section
variable [Host] {rt : Runtime} {S lanes ka : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {done : Nat → Bool} {first : Nat} {xs : List K} {m1 : MachineData}

/-- **`absorb` at `cO` in the memory of `d`**, from its state `s0` at the load of the `Once` word. `d` has the registers
that the claim uses as at the load (`hreg`, `hrsp`). Its memory has `absorb`'s frame as at the load (`hfr`), but for the
8 bytes below RSP, where a call puts its return address, and `memcpy`'s GOT slot (`hgot`). The frame and the header are
data memory. Nothing is asked of other memory. -/
theorem atO_of_load {X : BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s0 : MachineState} (hA : AtF ka m1 fsz σ0 S X Absorb.cLd P g s0 (rtRel σ0.own)) (hsh : Absorb.Shape st xs g)
    (hbl : Absorb.Block st first g) {d : MachineData}
    (hreg : ∀ r, calleeSaved r = true → d.regs.get64 r = s0.data.regs.get64 r) (hrsp : rspOf d = rspOf s0.data)
    (hdf : d.df = false)
    (hfr : ∀ i, 8 ≤ i → i < fsz + 8 → d.dmem.get? (rspOf m1 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i) =
      s0.data.dmem.get? (rspOf m1 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i))
    (hfm : Mapped d.dmem (rspOf m1 - BitVec.ofNat 64 fsz) (fsz + 8))
    (hgot : ∀ i < 8, d.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) =
      s0.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i))
    (hhdr : Mapped d.dmem (reg m1 .rdi) 328) : AtO ka st first xs m1 ⟨d, Host.addrOf (ka + Absorb.cO.i)⟩ := by
  have hE := Absorb.rs3_regions (k := ka) hA rfl rfl (d := s0.data)
  have hR : Absorb.cO.regions g =
      [(rspOf m1 - BitVec.ofNat 64 fsz, fsz + 8), (reg m1 .rdi, 328), (gotAddr "memcpy", 8)] := hE
  have hb0 : (Absorb.cLd.envAt ka g s0.data).regions[0]? = some (rspOf m1 - BitVec.ofNat 64 fsz, fsz + 8) := by
    rw [hE]; rfl
  have hb2 : (Absorb.cLd.envAt ka g s0.data).regions[2]? = some (gotAddr "memcpy", 8) := by rw [hE]; rfl
  have hret : word d.dmem (rspOf m1) = g 16 := by
    have hu := usize_known hA.m hA.m hb0 (off := fsz) (v := .var 16) (by decide) (by decide) (fun _ _ ↦ rfl)
    have hu' := ProverAsm.Bus.X64.UsizeAt.of_eq (d' := d.dmem) hu fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hfr _ (Nat.le_trans (by decide) (Nat.le_add_right _ _)) (by omega)
    rw [BitVec.sub_add_cancel] at hu'
    rw [ProverAsm.Bus.X64.word_of_usizeAt hu', BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  refine ⟨fun a ↦ ¬InRegions (Absorb.cO.regions g) a, fun _ _ ↦ True, g, ?_, hsh, hbl⟩
  refine ⟨rfl, ⟨hA.fixed.regs, hret.symm, hA.fixed.base⟩, ⟨hA.wf.noWrap, fun r b n hb i hi ↦ ?_, hA.wf.disjointOf⟩, ?_,
    fun _ h ↦ h, fun _ _ ↦ rfl,
    fun r b n hb _ i hi h ↦ h ⟨_, List.mem_of_getElem? hb, ProverAsm.Runtime.inRange_add hi⟩,
    fun r hr ↦ (by cases hr), hdf⟩
  · -- the regions are data memory
    show (d.dmem.get? _).isSome
    have hb' : (Absorb.cO.regions g)[r]? = some (b, n) := hb
    rw [hR] at hb'
    match r, hb' with
    | 0, hb' => cases hb'; exact hfm i hi
    | 1, hb' => cases hb'; exact hhdr i hi
    | 2, hb' => cases hb'; rw [hgot i hi]; exact hA.wf.mapped 2 _ _ hb2 i hi
    | _ + 3, hb' => simp at hb'
  · refine Cut2.match_of (c := Absorb.cO) (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_)
      (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) fun _ h ↦ by cases h
    · -- the registers
      have hp' : p ∈ Absorb.claimRegs := hp
      simp only [Absorb.claimRegs, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hrsp.trans (hA.m.regs .rsp (.ptr 0 8) (by decide +kernel))
      · exact (hreg .r15 rfl).trans (hA.m.regs .r15 (.ptr 1 0) (by decide +kernel))
      · exact (hreg .rbx rfl).trans (hA.m.regs .rbx (.var 24) (by decide +kernel))
      · exact (hreg .r14 rfl).trans (hA.m.regs .r14 (.var 25) (by decide +kernel))
      · exact (hreg .r13 rfl).trans (hA.m.regs .r13 (.var 3) (by decide +kernel))
      · exact (hreg .r12 rfl).trans (hA.m.regs .r12 (.var 21) (by decide +kernel))
      · exact (hreg .rbp rfl).trans (hA.m.regs .rbp (.var 20) (by decide +kernel))
    · -- the words
      have key := hA.m.known w hw i hi
      have e : d.dmem.get? ((Absorb.cLd.envAt ka g s0.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
          s0.data.dmem.get? ((Absorb.cLd.envAt ka g s0.data).base w.r + BitVec.ofNat 64 (w.off + i)) := by
        rcases cO_words_call w hw with ⟨hr, h8, hn⟩ | ⟨hr, hn⟩
        · rw [hr, Env.base_eq hb0]; exact hfr _ (by omega) (by omega)
        · rw [hr, Env.base_eq hb2]; exact hgot _ (by omega)
      have ev : w.v.eval (Absorb.cLd.envAt ka g s0.data) = w.v.eval (Absorb.cO.envAt ka g d) := by
        have hw' : w ∈ Absorb.pushW ++ Absorb.gotW ++ Absorb.claimW := hw
        simp only [Absorb.pushW, Absorb.gotW, Absorb.claimW, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      exact e.trans (key.trans (congrArg (fun x ↦ some (byteOf x i)) ev))
    · -- `memcpy`'s slot
      have hp' : p = (gotLabel "memcpy", 2) := List.mem_singleton.mp hp
      subst hp'
      exact hA.m.labels (gotLabel "memcpy") 2 rfl

/-- `c13` is `cO` at another directive. -/
theorem c13_of_cO {m : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {d : MachineData} {pc : Int64}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 ka m fsz Out H Absorb.cO P g ⟨d, pc⟩ rel) :
    At2 ka m fsz Out H Absorb.c13 P g ⟨d, Host.addrOf (ka + Absorb.c13.i)⟩ rel :=
  ⟨rfl, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

variable {st' : Builder} {σ : RtState} {fl : BitVec 64 × Nat} {d : MachineData}
  {tr : MachineState → (MachineState → Prop) → Prop}

/-- **From `initialize`'s return to the claim's `xchgb`**, or a panic for a block that is not `Whole`, in the memory there, under any step relation that
takes `absorb`'s own steps. `h` is `absorb`'s precondition in that memory, the runtime at `σ`, for a builder of the same
shape that holds its flags `fl`. -/
theorem tail_back (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hO : AtO ka st first xs m1 ⟨d, Host.addrOf (ka + Absorb.cO.i)⟩) (hS : fsz ≤ S)
    (hst : st'.leaves = st.leaves ∧ st'.cut = st.cut ∧ st'.numLeaves = st.numLeaves)
    (h : AbsorbPreW rt S lanes σ st' np up ups (some fl) done first xs { m1 with dmem := d.dmem })
    (hlift : Absorb.LiftL S { m1 with dmem := d.dmem } tr) :
    let m := { m1 with dmem := d.dmem }
    Eventually tr (fun s ↦ (AtStop s ∧ ¬ Absorb.Whole st' first xs (some fl)) ∨ ∃ g, AtF ka m fsz σ S (Xa m st' np up ups (some fl)) Absorb.cX
      (PX rt S σ m (Xa m st' np up ups (some fl)) (Xn m st' np up ups) st' (some fl) done first xs) g s
      (rtRel σ.own)) ⟨d, Host.addrOf (ka + Absorb.cO.i)⟩ := by
  obtain ⟨g, hF⟩ := hO.to_cO hS hst h
  exact Absorb.claim_tailR hlift hpa h hS (.inl hF)

/-- **From a load of `0` to the claim's `xchgb`** (`tail_back`), from `c13`. -/
theorem tail_found (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hO : AtO ka st first xs m1 ⟨d, Host.addrOf (ka + Absorb.cO.i)⟩) (hS : fsz ≤ S)
    (hst : st'.leaves = st.leaves ∧ st'.cut = st.cut ∧ st'.numLeaves = st.numLeaves)
    (h : AbsorbPreW rt S lanes σ st' np up ups (some fl) done first xs { m1 with dmem := d.dmem })
    (hlift : Absorb.LiftL S { m1 with dmem := d.dmem } tr) :
    let m := { m1 with dmem := d.dmem }
    Eventually tr (fun s ↦ (AtStop s ∧ ¬ Absorb.Whole st' first xs (some fl)) ∨ ∃ g, AtF ka m fsz σ S (Xa m st' np up ups (some fl)) Absorb.cX
      (PX rt S σ m (Xa m st' np up ups (some fl)) (Xn m st' np up ups) st' (some fl) done first xs) g s
      (rtRel σ.own)) ⟨d, Host.addrOf (ka + Absorb.c13.i)⟩ := by
  obtain ⟨g, hF⟩ := hO.to_cO hS hst h
  exact Absorb.claim_tailR hlift hpa h hS (.inr (c13_of_cO hF))

end

end

#guard_axioms atO_of_load
#guard_axioms tail_back
#guard_axioms tail_found

end ProverAsm.Commit.X64.Keep
