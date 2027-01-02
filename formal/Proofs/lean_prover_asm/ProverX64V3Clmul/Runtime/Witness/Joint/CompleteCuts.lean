import ProverX64V3Clmul.Runtime.Witness.Joint.JointC5
import ProverAsm.Commit.X64.Complete.Inv
import ProverAsm.Heavy

/-!
# States at the two loops of `MerkleBuilder::complete`

`cut10` and `cut5`: on the joint host, a state at the head of each loop of `complete` that climbs a tree (`c10`, `c5`) with the loop's facts (`P10`, `P5`), and the call's precondition (`PreC`). The builder has 16 leaves, all written and zero. At `c10` the call is on the leaves from 0 to 7, at `c5` on all 16. The memory is the one of the entry: the words that the code would have spilled are on the stack at the entry too. So no run is shown to come to these states.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness.Place.Stand
open ProverAsm.Contract.Commit.Merkle
open ProverAsm.Witness.TwoState ProverAsm.Witness.Place.All ProverAsm.Witness.PlaceCells XmssAsm.Witness
open ProverAsm.Witness.Commit (Ent w usizeAt_of)
open LeanVM.Parameters
open ProverAsm.Model.Merkle LeanVM.Semantics LeanVM.Protocol.KeccakHash ProverAsm.Statement.Commit
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Commit.X64.Complete (Call PreC c10 c5 fsz)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

set_option maxRecDepth 100000

/-- A builder of 16 leaves, uncut, rows of 8 bytes hashed directly, at the batch width `4`; its leaves written (`0`). -/
def stL : Builder :=
  ⟨16, 0, ⟨8, 8, 0⟩, 4, fun j i => if j = 0 ∧ i < 16 then some #v[0, 0, 0, 0] else none, fun _ _ => 0⟩

/-- The five levels' counters. -/
abbrev upsL : List (BitVec 64) := [0x20022000#64, 0x20022100#64, 0x20022200#64, 0x20022300#64, 0x20022400#64]

/-- The builder's bytes in memory, by field (`BuilderAt`), the leaves, and the frame's words. -/
def esL : List Ent := [
  (pB, 8, w 0), (off pB 8, 8, w 8), (off pB 16, 200, stateBytes (zeroPrefix keccakF1600 0)),
  (off pB 224, 8, w 31), (off (off pB 224) 8, 8, w npB.toNat), (off (off pB 224) 16, 8, w 31),
  (off pB 248, 8, w npB.toNat), (off pB 256, 8, w 16), (off pB 264, 8, w 0), (off pB 272, 8, w upB.toNat),
  (off pB 280, 8, w 5), (off pB 304, 8, w 3), (off pB 312, 8, w 16), (off pB 320, 8, w 0),
  (npB, 512, List.replicate 512 0),
  (off upB (16 * 0), 8, w 0x20022000), (off upB (16 * 0 + 8), 8, w 1), (off upB (16 * 1), 8, w 0x20022100), (off upB (16 * 1 + 8), 8, w 1),
  (off upB (16 * 2), 8, w 0x20022200), (off upB (16 * 2 + 8), 8, w 1), (off upB (16 * 3), 8, w 0x20022300), (off upB (16 * 3 + 8), 8, w 1),
  (off upB (16 * 4), 8, w 0x20022400), (off upB (16 * 4 + 8), 8, w 1),
  (off 0x20022000#64 (8 * 0), 8, w 0), (off 0x20022100#64 (8 * 0), 8, w 0), (off 0x20022200#64 (8 * 0), 8, w 0),
  (off 0x20022300#64 (8 * 0), 8, w 0), (off 0x20022400#64 (8 * 0), 8, w 0),
  (0x200FFFA8#64, 8, w pB.toNat), (0x200FFFB0#64, 8, w 1), (0x200FFFB8#64, 8, w 8), (0x200FFFC0#64, 8, w 0), (0x200FFFC8#64, 8, w 1), (0x200FFFD0#64, 8, w 32),
  (0x200FFFD8#64, 8, w 0), (0x200FFFE0#64, 8, w 0), (0x200FFFE8#64, 8, w 0), (0x200FFFF0#64, 8, w 0), (0x200FFFF8#64, 8, w 0), (0x20100000#64, 8, w 0), (0x20100008#64, 8, w 0)]

theorem data_L : Data esL where
  len := by unfold esL; decide +kernel
  lay := by unfold esL; decide +kernel
  area := by unfold esL; decide +kernel

/-- The builder's regions. -/
abbrev rsL : List (BitVec 64 × Nat) :=
  [(pB, 328), (npB, 992), (upB, 80), (0x20022000#64, 8), (0x20022100#64, 8), (0x20022200#64, 8), (0x20022300#64, 8), (0x20022400#64, 8)]

theorem regions_L : builderRegions pB npB upB upsL none stL = rsL := by decide

theorem regs_L : CallRegs rsL 0x200F0008 0x20100008 := area_regs (by decide +kernel) (by unfold Apart; decide +kernel)

section
variable [End]

/-- The memory. -/
abbrev dLv : DataMem := dT slotOf (startOf cellsAt) esL

/-- The entry of `complete(0, 0, n)` on that builder. -/
def mLv (n : Nat) : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20010000, rsi := 0, rdx := 0, rcx := UInt64.ofNat n }
  dmem := dLv
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- The call. -/
def cLv (n : Nat) : Call where
  S := sC
  S0 := 64
  rt := wrt 64
  m0 := mLv n
  st := stL
  np := npB
  up := upB
  ups := upsL
  fp := none
  level := 0
  first := 0
  n := n
  pin _ := True

theorem hold_L (i : Nat) (h : i < 43) : HoldsAt dLv (esL[i]'h).1 (esL[i]'h).2.2 := dT_holds data_L _ (List.getElem_mem h)

theorem stack_L (n : Nat) : StackAt (mLv n) sC 0x200F0008 0x20100008 where
  rsp := rfl
  room := by decide
  low := by decide
  top := by decide

theorem u_L (i : Nat) (h : i < 43) {n : Nat} (hb : (esL[i]'h).2.2 = w n) (hn : n < 2 ^ 64) : UsizeAt dLv (esL[i]'h).1 n :=
  by
  have hh := hold_L i h
  rw [hb] at hh
  exact usizeAt_of hh hn

theorem u_at (i : Nat) (h : i < 43) {a : BitVec 64} {n : Nat} (ha : (esL[i]'h).1 = a) (hb : (esL[i]'h).2.2 = w n) (hn : n < 2 ^ 64) : UsizeAt dLv a n := ha ▸ u_L i h hb hn

/-- **The builder is in memory.** -/
theorem builderAt_L : BuilderAt dLv pB 4 stL npB upB upsL none := by
  have u := u_L
  refine ⟨rfl, ⟨4, rfl, by decide⟩, by decide, ⟨u 1 (by decide) rfl (by decide), ?_⟩,
    ⟨31, u 3 (by decide) rfl (by decide), u 4 (by decide) rfl (by decide), u 5 (by decide) rfl (by decide), by decide, by decide, by decide, by decide⟩,
    u 6 (by decide) rfl (by decide), u 7 (by decide) rfl (by decide), u 8 (by decide) rfl (by decide),
    u 12 (by decide) rfl (by decide), u 13 (by decide) rfl (by decide), by unfold NoWrap; decide,
    (show Mapped _ (BitVec.ofNat 64 0x20020000) 992 from dT_mapped data_L (by decide)), ?_,
    u 9 (by decide) rfl (by decide), u 10 (by decide) rfl (by decide), by decide, ?_, ?_⟩
  · show (if (8 : Nat) = 8 then _ else _)
    rw [ite_eq_left rfl]
    exact ⟨u 0 (by decide) rfl (by decide), hold_L 2 (by decide)⟩
  · intro j i v _ _ hi hv
    by_cases h : j = 0 ∧ i < 16
    · obtain ⟨rfl, h16⟩ := h
      have hv : (if 0 = 0 ∧ i < 16 then some #v[0, 0, 0, 0] else none) = some v := hv
      rw [ite_eq_left ⟨rfl, h16⟩] at hv
      have hv := Option.some.inj hv
      subst hv
      rw [show LeanVM.Protocol.KeccakHash.digestBytes #v[0, 0, 0, 0] = List.replicate 32 0 by decide]
      intro t ht
      have ht : t < 32 := by simpa using ht
      have hh := hold_L 14 (by decide) (32 * i + t) (by show _ < (List.replicate 512 (0 : UInt8)).length; rw [List.length_replicate]; omega)
      show dLv.get? (off npB (32 * (flatStart 16 0 - flatStart 16 0 + i)) + BitVec.ofNat 64 t) = _
      rw [show flatStart 16 0 - flatStart 16 0 + i = i by omega, ProverAsm.Statement.Commit.off, BitVec.add_assoc, ← BitVec.ofNat_add, List.getElem_replicate]
      refine hh.trans (congrArg some ?_)
      exact List.getElem_replicate ..
    · have hv : (if j = 0 ∧ i < 16 then some #v[0, 0, 0, 0] else none) = some v := hv
      rw [ite_eq_right h] at hv
      cases hv
  · intro j hj
    have hj : j < 5 := hj
    have one : ∀ {a : BitVec 64}, UsizeAt dLv (off a (8 * 0)) 0 → ∀ u < 1, UsizeAt dLv (off a (8 * u)) 0 := fun h i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact h
    interval_cases j
    · exact ⟨u 15 (by decide) rfl (by exact (by decide : 0x20022000 < 2 ^ 64)), u 16 (by decide) rfl (by exact (by decide : 1 < 2 ^ 64)), one (u 25 (by decide) rfl (by decide))⟩
    · exact ⟨u 17 (by decide) rfl (by exact (by decide : 0x20022100 < 2 ^ 64)), u 18 (by decide) rfl (by exact (by decide : 1 < 2 ^ 64)), one (u 26 (by decide) rfl (by decide))⟩
    · exact ⟨u 19 (by decide) rfl (by exact (by decide : 0x20022200 < 2 ^ 64)), u 20 (by decide) rfl (by exact (by decide : 1 < 2 ^ 64)), one (u 27 (by decide) rfl (by decide))⟩
    · exact ⟨u 21 (by decide) rfl (by exact (by decide : 0x20022300 < 2 ^ 64)), u 22 (by decide) rfl (by exact (by decide : 1 < 2 ^ 64)), one (u 28 (by decide) rfl (by decide))⟩
    · exact ⟨u 23 (by decide) rfl (by exact (by decide : 0x20022400 < 2 ^ 64)), u 24 (by decide) rfl (by exact (by decide : 1 < 2 ^ 64)), one (u 29 (by decide) rfl (by decide))⟩
  · exact ProverAsm.Witness.TranscriptTier.wordAt_of_holdsAt (n := 4) (hold_L 11 (by decide)) (by decide)

/-- **The call's precondition.** -/
theorem preC_L (n : Nat) : PreC (cLv n) := by
  have hD := data_L
  have hs := stack_L n
  have hmem : (mLv n).dmem = dT slotOf (startOf cellsAt) esL := rfl
  have hpre := hs.rtPre factsS hD hmem
  have hR := regs_L
  have hreg : ProverAsm.Statement.Commit.X64.Regions sT (mLv n) sC rsL := hR.regions factsS hs
  have hgot := (ProverAsm.Bus.X64.gotAt_of_regions (syms := ["memcpy"]) hpre hreg (by decide)).1
  rw [show (rsL : List (BitVec 64 × Nat)).filter (fun r => 0 < r.2) = rsL from rfl] at hgot
  have hrs : (cLv n).rs = rsL := regions_L
  have hrule : DataRule (wrt 64) (fun p ↦ scratchRet (mLv n) sC p ∨ (cLv n).X p) (mLv n) := by
    refine DataRule.of_inv (CallRule.of (show (0x20100008#64).toNat % 16 = 8 by decide) rfl) hpre.2.1 fun q hq ↦ hq.elim (hpre.2.2.2.1 q) ?_
    rintro ⟨r, hr, hin⟩
    have e : q = r.1 + BitVec.ofNat 64 (q - r.1).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [e]
    have hr : r ∈ (builderRegions pB npB upB upsL none stL).tail := hr
    rw [regions_L] at hr
    exact (hreg.1 r (List.mem_of_mem_tail hr)).2.1 _ hin
  refine ⟨hpre.1, hrule, builderAt_L, dT_mapped hD (A := 0x20010000) (n := 328) (by decide), by show ProverAsm.Contract.Commit.Merkle.NodesBound stL; unfold ProverAsm.Contract.Commit.Merkle.NodesBound; decide, ?_, ?_,
    hs.tables factsS hD hmem fun t ht => ProverAsm.Contract.Prove.EntryImage.absorb_mem ht, ?_, ?_, Nat.le_refl _⟩
  · rw [hrs]
    exact fun r hr => hs.off (hR.noWrap r hr) (hR.stack r hr)
  · rw [hrs]
    exact hR.apart
  · rw [hrs]
    intro r hr t ht
    obtain ⟨A, e, h1⟩ := ProverAsm.Witness.EntryProve.region_at factsS
      (List.mem_append_left _ (ProverAsm.Contract.Prove.EntryImage.table_fixed (ProverAsm.Contract.Prove.EntryImage.absorb_mem ht)))
    have e : (Kraken.label! t.1).toBitVec = BitVec.ofNat 64 A := e
    have h1 : A + t.2.length ≤ 0x5000000 := h1
    refine .inr ?_
    rw [e, ProverAsm.Witness.EntryLoaded.nat_ofNat (by omega)]
    have : 0x20000000 ≤ r.1.toNat := (by decide : ∀ r ∈ rsL, 0x20000000 ≤ r.1.toNat) r hr
    omega
  · rw [hrs]
    exact hgot

/-! ## The two loops -/

/-- The ghosts at a loop's head: a group of `n` leaves, `h` its climb's height, `l` the levels left. -/
def gLv (n h l : Nat) (m : MachineData) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG m fsz j else match j with
  | 20 => BitVec.ofNat 64 n
  | 23 => BitVec.ofNat 64 h
  | 24 => BitVec.ofNat 64 h
  | 25 => 32
  | 28 => BitVec.ofNat 64 n
  | 29 => BitVec.ofNat 64 l
  | 30 => 32
  | 42 => 16
  | 43 => npB
  | _ => 0

/-- The state at `c10`, directive 44 of code placed at `k`. -/
def s10 (k : Nat) : MachineState :=
  ⟨{ regs := { rsp := 0x200FFFA0, r14 := 8, rsi := 8, r15 := 1, rdx := 32, r12 := 0x20020000 }, dmem := dLv, fsBase := 0 }, Host.addrOf (k + 44)⟩

/-- The state at `c5`, directive 147. -/
def s5 (k : Nat) : MachineState :=
  ⟨{ regs := { rsp := 0x200FFFA0, r13 := 16, rsi := 16, r12 := 4, rdx := 32, rbx := 32, r14 := 0x20020000 }, dmem := dLv, fsBase := 0 }, Host.addrOf (k + 147)⟩

theorem fixed_L (n h l : Nat) : Fixed (mLv n) fsz (gLv n h l (mLv n)) where
  regs r := by
    have : r.idx < 18 := by cases r <;> decide
    unfold gLv
    rw [ite_eq_left this]
    exact fixedG_reg (mLv n) fsz r
  ret := rfl
  base := by show fixedG (mLv n) fsz 17 + _ = _; exact (by decide : 0x20100008#64 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 fsz = 0x20100008#64)

theorem env_regions (c : Cut2) (hc : c.rs = ProverAsm.Commit.X64.Complete.rs2) (k n h l : Nat) (d : MachineData) :
    (c.envAt k (gLv n h l (mLv n)) d).regions = (ProverAsm.Commit.X64.Complete.entry.envAt k (ProverAsm.Commit.X64.Complete.g0 (mLv n)) (mLv n)).regions := by
  rw [ProverAsm.Commit.X64.Complete.entry_regions]
  show c.rs.map _ = _
  rw [hc]
  rfl

/-- The stack's words at a loop's head, from the entries. -/
theorem word_L (i : Nat) (h : i < 43) {a v : BitVec 64} (ha : (esL[i]'h).1 = a) (hb : (esL[i]'h).2.2 = w v.toNat) : ∀ j < 8, dLv.get? (a + BitVec.ofNat 64 j) = some (Sym.byteOf v j) := fun j hj ↦ by
  have := ProverAsm.Bus.X64.wordAt_of_usizeAt (u_L i h hb (BitVec.isLt v))
  rw [ha] at this
  rw [this.byte hj, ProverAsm.Commit.X64.Keep.byteOf_digit]

theorem ret_L (n : Nat) : word (mLv n).dmem (rspOf (mLv n)) = 0#64 := by
  have h := u_at 42 (by decide) (a := 0x20100008#64) (n := 0) (by decide) (by decide) (by decide)
  rw [show rspOf (mLv n) = 0x20100008#64 from rfl, show (mLv n).dmem = dLv from rfl]
  exact ProverAsm.Bus.X64.word_of_usizeAt h

theorem base_L (c : Cut2) (hc : c.rs = ProverAsm.Commit.X64.Complete.rs2) (k n h l : Nat) (d : MachineData) :
    (c.envAt k (gLv n h l (mLv n)) d).base 0 = 0x200FFF98#64 ∧ (c.envAt k (gLv n h l (mLv n)) d).base 1 = pB := by
  unfold Env.base
  rw [env_regions c hc, ProverAsm.Commit.X64.Complete.entry_regions]
  exact ⟨(by decide : 0x20100008#64 - BitVec.ofNat 64 fsz = 0x200FFF98#64), rfl⟩

/-- A word of the cut, from an entry. -/
theorem knownL {c : Cut2} (hc : c.rs = ProverAsm.Commit.X64.Complete.rs2) {k n h l : Nat} {d : MachineData} (hd : d.dmem = dLv) {o : Nat} {v : Sym} {u : BitVec 64} (i : Nat) (hi : i < 43)
    (ha : (esL[i]'hi).1 = 0x200FFF98#64 + BitVec.ofNat 64 o) (hb : (esL[i]'hi).2.2 = w u.toNat) (hv : v.eval (c.envAt k (gLv n h l (mLv n)) d) = u) :
    ∀ j < 8, d.dmem.get? ((c.envAt k (gLv n h l (mLv n)) d).base 0 + BitVec.ofNat 64 (o + j)) = some (Sym.byteOf (v.eval (c.envAt k (gLv n h l (mLv n)) d)) j) := fun j hj ↦ by
  rw [(base_L c hc k n h l d).1, hv, hd, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact word_L i hi ha hb j hj

/-- The saved registers' words, zeros. -/
theorem pushL {c : Cut2} (hc : c.rs = ProverAsm.Commit.X64.Complete.rs2) {k n h l : Nat} {d : MachineData} (hd : d.dmem = dLv) : ∀ x ∈ ProverAsm.Commit.X64.Complete.pushW, ∀ j < x.n,
    d.dmem.get? ((c.envAt k (gLv n h l (mLv n)) d).base x.r + BitVec.ofNat 64 (x.off + j)) = some (Sym.byteOf (x.v.eval (c.envAt k (gLv n h l (mLv n)) d)) j) := by
  refine List.forall_mem_cons.2 ⟨knownL (u := 0#64) hc hd 42 (by decide) (by decide) (by decide) (ret_L n),
    List.forall_mem_cons.2 ⟨knownL (u := 0#64) hc hd 41 (by decide) (by decide) (by decide) ((fixed_L n h l).regs .rbp),
    List.forall_mem_cons.2 ⟨knownL (u := 0#64) hc hd 40 (by decide) (by decide) (by decide) ((fixed_L n h l).regs .r15),
    List.forall_mem_cons.2 ⟨knownL (u := 0#64) hc hd 39 (by decide) (by decide) (by decide) ((fixed_L n h l).regs .r14),
    List.forall_mem_cons.2 ⟨knownL (u := 0#64) hc hd 38 (by decide) (by decide) (by decide) ((fixed_L n h l).regs .r13),
    List.forall_mem_cons.2 ⟨knownL (u := 0#64) hc hd 37 (by decide) (by decide) (by decide) ((fixed_L n h l).regs .r12),
    List.forall_mem_cons.2 ⟨knownL (u := 0#64) hc hd 36 (by decide) (by decide) (by decide) ((fixed_L n h l).regs .rbx),
    fun _ h ↦ absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩

/-- The climb's locals. -/
theorem climbL {c : Cut2} (hc : c.rs = ProverAsm.Commit.X64.Complete.rs2) {k : Nat} {d : MachineData} (hd : d.dmem = dLv) :
    let P := fun x : Write ↦ ∀ j < x.n, d.dmem.get? ((c.envAt k (gLv 8 1 1 (mLv 8)) d).base x.r + BitVec.ofNat 64 (x.off + j)) = some (Sym.byteOf (x.v.eval (c.envAt k (gLv 8 1 1 (mLv 8)) d)) j)
    P ⟨0, 16, 8, .ptr 1 0⟩ ∧ ∀ x ∈ ([⟨0, 24, 8, .var 23⟩, ⟨0, 32, 8, .var 20⟩, ⟨0, 40, 8, .var 22⟩, ⟨0, 48, 8, .var 24⟩, ⟨0, 56, 8, .var 25⟩] : List Write), P x := by
  have h1 : (Sym.ptr 1 0).eval (c.envAt k (gLv 8 1 1 (mLv 8)) d) = pB := (BitVec.add_zero _).trans (base_L c hc k 8 1 1 d).2
  have h23 : (Sym.var 23).eval (c.envAt k (gLv 8 1 1 (mLv 8)) d) = 1#64 := rfl
  have h20 : (Sym.var 20).eval (c.envAt k (gLv 8 1 1 (mLv 8)) d) = 8#64 := rfl
  have h22 : (Sym.var 22).eval (c.envAt k (gLv 8 1 1 (mLv 8)) d) = 0#64 := rfl
  have h24 : (Sym.var 24).eval (c.envAt k (gLv 8 1 1 (mLv 8)) d) = 1#64 := rfl
  have h25 : (Sym.var 25).eval (c.envAt k (gLv 8 1 1 (mLv 8)) d) = 32#64 := rfl
  refine ⟨knownL hc hd 30 (by decide) (by decide) (by decide) h1, ?_⟩
  exact List.forall_mem_cons.2 ⟨knownL hc hd 31 (by decide) (by decide) (by decide) h23, List.forall_mem_cons.2 ⟨knownL hc hd 32 (by decide) (by decide) (by decide) h20, List.forall_mem_cons.2 ⟨knownL hc hd 33 (by decide) (by decide) (by decide) h22,
    List.forall_mem_cons.2 ⟨knownL hc hd 34 (by decide) (by decide) (by decide) h24, List.forall_mem_cons.2 ⟨knownL hc hd 35 (by decide) (by decide) (by decide) h25, fun _ h ↦ absurd h List.not_mem_nil⟩⟩⟩⟩⟩

theorem wf_L {c : Cut2} (hc : c.rs = ProverAsm.Commit.X64.Complete.rs2) (hr : c.ro = [1]) {k n h l : Nat} {d : MachineData} (hd : d.dmem = dLv) : (c.envAt k (gLv n h l (mLv n)) d).WFRo := by
  have hw := (preC_L n).entry_wf (k := k)
  have e := env_regions c hc k n h l d
  refine ⟨fun r b s hx ↦ hw.noWrap r b s (e ▸ hx), fun r b s hx i hi ↦ ?_, fun r r' b b' s s' hro hne h1 h2 ↦ hw.disjointOf r r' b b' s s' ?_ hne (e ▸ h1) (e ▸ h2)⟩
  · have := hw.mapped r b s (e ▸ hx) i hi
    show (d.dmem.get? _).isSome
    rw [hd]
    exact this
  · exact fun hx ↦ hro (by show r ∈ c.ro; rw [hr]; exact hx)

theorem outer_L {c : Cut2} (hc : c.rs = ProverAsm.Commit.X64.Complete.rs2) (k n h l : Nat) : ∀ (r : Nat) (b : BitVec 64) (s : Nat), (c.regions (gLv n h l (mLv n)))[r]? = some (b, s) →
    ∀ i < s, ¬ (cLv n).Out (b + BitVec.ofNat 64 i) := fun r b s hx i hi ↦ by
  have e := env_regions c hc k n h l (mLv n)
  exact ((preC_L n).entry_at (k := k)).outer r b s (by
    have hx : (c.envAt k (gLv n h l (mLv n)) (mLv n)).regions[r]? = some (b, s) := hx
    rw [e] at hx
    exact hx) List.not_mem_nil i hi

omit [End] in
/-- The call on the leaves from 0 to 7 is safe. -/
theorem okL : Builder.CompleteOk keccakF1600 64 stL 0 0 8 := by
  refine ⟨fun i _ hi ↦ ?_, ?_⟩
  · rw [show stL.nodes 0 i = if 0 = 0 ∧ i < 16 then some #v[0, 0, 0, 0] else none from rfl, ite_eq_left ⟨rfl, by omega⟩]
    rfl
  · rw [ite_eq_right (by decide)]
    exact ⟨(by decide : 0 + 4 < 2 ^ 64), fun h ↦ absurd h (by exact (by decide : ¬ 0 + 4 = 8))⟩

/-- **A state at the head of the loop that climbs a group** (`c10`), the group of the leaves from 0 to 7. -/
theorem cut10 (k : Nat) : PreC (cLv 8) ∧ At2 k (cLv 8).m0 fsz (cLv 8).Out (cLv 8).Hx c10 (cLv 8).P10 (gLv 8 1 1 (mLv 8)) (s10 k) := by
  have hp := preC_L 8
  refine ⟨hp, ?_⟩
  exact {
    pc := rfl
    fixed := fixed_L 8 1 1
    wf := wf_L rfl rfl rfl
    m := by
      refine Cut2.match_of (ret := (Host.addrOf (k + c10.ret)).toBitVec) ?_ ?_ (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      · refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl,
          List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩
        exact (by decide : 0x200FFFA0#64 = 0x20100008#64 - BitVec.ofNat 64 fsz + BitVec.ofInt 64 8)
      · exact List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨pushL (c := c10) rfl rfl, List.forall_mem_singleton.2 (climbL (c := c10) rfl (d := (s10 k).data) rfl).1⟩, (climbL (c := c10) rfl (d := (s10 k).data) rfl).2⟩
    kept := fun _ h ↦ h
    frame := fun _ _ ↦ rfl
    outer := fun r b s hx _ ↦ outer_L (c := c10) rfl k 8 1 1 r b s hx
    born := fun _ h ↦ absurd h List.not_mem_nil
    p := by
      refine ⟨0, ⟨rfl, rfl, 64, stL, ⟨rfl, okL, (by exact (by decide : Nat.log2 16 - 0 + 1 + (if 8 < 8 then 1 else 0) ≤ 64)), Nat.zero_le _, ⟨3, rfl⟩, rfl, (by exact (by decide : 0 + 8 ≤ 16 >>> 0)), (by exact (by decide : 8 ≠ 16 >>> 0)), trivial⟩, (by exact (by decide : 1 = Builder.climbHeight 4 8)), rfl, Nat.zero_le _, hp.mem0.1, hp.mem0.2⟩,
        ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, (by exact (by decide : 0 < 1))⟩ }

/-- **A state at the head of the loop that climbs the whole level** (`c5`), its 16 leaves. -/
theorem cut5 (k : Nat) : PreC (cLv 16) ∧ At2 k (cLv 16).m0 fsz (cLv 16).Out (cLv 16).Hx c5 (cLv 16).P5 (gLv 16 1 4 (mLv 16)) (s5 k) := by
  have hp := preC_L 16
  refine ⟨hp, ?_⟩
  exact {
    pc := rfl
    fixed := fixed_L 16 1 4
    wf := wf_L rfl rfl rfl
    m := by
      refine Cut2.match_of (ret := (Host.addrOf (k + c5.ret)).toBitVec) ?_ (pushL (c := c5) rfl rfl) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
        (fun _ h ↦ absurd h List.not_mem_nil)
      refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl,
          List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩
      exact (by decide : 0x200FFFA0#64 = 0x20100008#64 - BitVec.ofNat 64 fsz + BitVec.ofInt 64 8)
    kept := fun _ h ↦ h
    frame := fun _ _ ↦ rfl
    outer := fun r b s hx _ ↦ outer_L (c := c5) rfl k 16 1 4 r b s hx
    born := fun _ h ↦ absurd h List.not_mem_nil
    p := by
      refine ⟨0, ⟨rfl, rfl, stL, ⟨rfl, rfl, Nat.zero_le _, Nat.zero_le _, fun i hi ↦ ?_, trivial⟩, Nat.zero_le _, hp.mem0.1, hp.mem0.2⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, (by exact (by decide : 0 + 4 = Nat.log2 16)), (by exact (by decide : 0 < 4))⟩
      show (stL.nodes 0 i).isSome
      have hi : i < 16 := hi
      rw [show stL.nodes 0 i = if 0 = 0 ∧ i < 16 then some #v[0, 0, 0, 0] else none from rfl, ite_eq_left ⟨rfl, hi⟩]
      rfl }

end

#guard_axioms cut10
#guard_axioms cut5

end ProverX64V3Clmul.Runtime.Witness.Joint
