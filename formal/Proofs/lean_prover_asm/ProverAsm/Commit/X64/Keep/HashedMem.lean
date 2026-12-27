module

public import ProverAsm.Commit.X64.Absorb.SiteBytes
public import ProverAsm.Commit.X64.Keep.SegCutTree
public import ProverAsm.Heavy

/-!
# Memory represents the block's hashed builder

`absorb` hashes its block before it calls `complete`. The model does the same in one step, from the builder `st` to
`Absorb.hashedSt st first xs`. This file gives the memory side of that step.

- `Absorb.grows_hashed`: the hashed builder keeps every written node of `st`.
- `Absorb.repMem_of_writes`: memory represents a builder `st1` that keeps the nodes of `st`, if it holds `st1`
  (`BuilderAt`) and the other bytes of the nodes and the counters are as at `absorb`'s entry.
- `Absorb.repMem_hashed`: the same for the hashed builder.
- `XaddCall.repMem`: `complete`'s entry memory represents the hashed builder, for a call of `complete` that is at its
  first `lock xadd`.
- `cS_to_xaddRep`: the run `cS_to_xaddIn` with that fact at its end.

All of them take `absorb`'s entry memory `m0` as the anchor. The nodes and the counters outside the hashed builder's
bytes are as at `m0`. The bytes that the claim itself has changed since `m0` are others: the block's flag, the
`OnceLock` and new flags if there were none, the stack, and the runtime's memory. `RepMem` does not read them.

Not here: the nodes and the counters that other claims write after `m0`. The facts at `cS` (`Absorb.PS`) say that there
are none. An anchor that permits them is still open.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.KeccakHash
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Finish

@[expose] public section

/-- **The block's hashed builder keeps every written node**: the leaves are written before the chunks climb, and each
chunk is aligned to the cut (`scratch_written`). -/
theorem grows_hashed {st : Builder} {first : Nat} {xs : List K} {g : Nat → BitVec 64} (hsh : Shape st xs g)
    (hbl : Block st first g) (hc8 : st.cut ≤ 8) : Builder.Grows st (hashedSt st first xs) := by
  have hcb := cut_le_block hsh hbl
  obtain ⟨hpow, -, hal, -⟩ := hbl
  have hlen := (rows_length hsh).trans hpow
  rw [hpow] at hal
  generalize (g 25).toNat = b at hcb hal hlen
  obtain ⟨hh1, hh2⟩ := Builder.hashLeaves_written (π := keccakF1600) st first (rowsOf st.leaves.rowBytes xs)
  rw [hlen] at hh2
  unfold hashedSt
  split
  · exact hh1
  · have hqb : min b 8 ≤ b := Nat.min_le_left _ _
    dsimp only
    rw [hlen, Builder.min_scratch]
    refine hh1.trans (Builder.scratch_written (π := keccakF1600) st.cut (min b 8) first (by omega)
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 hqb) (Nat.dvd_of_mod_eq_zero hal)) (List.range (2 ^ b / 2 ^ min b 8))
      (leavesSt st first xs) (by simp) fun k hk i h1 h2 => ?_).1
    rw [List.mem_range, Nat.pow_div hqb (by decide)] at hk
    refine hh2 i (Nat.le_trans (Nat.le_add_right _ _) h1) (Nat.lt_of_lt_of_le h2 ?_)
    have : (k + 1) * 2 ^ min b 8 ≤ 2 ^ b :=
      calc (k + 1) * 2 ^ min b 8 ≤ 2 ^ (b - min b 8) * 2 ^ min b 8 := Nat.mul_le_mul_right _ hk
        _ = 2 ^ b := by rw [← Nat.pow_add]; congr 1; omega
    rw [Nat.succ_mul] at this
    omega

section
variable [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {m0 : MachineData}

/-- **Memory that holds `st1` represents it**: `st1` keeps every written node of `st`, `absorb`'s entry memory
represents `st`, and in `d` each byte of the nodes and the counters that `st1` does not write is as at the entry
(`hkeep`). A node that `st1` does not hold has the entry's bytes, which `RepMem` says are those of `d0`. -/
theorem repMem_of_writes {uptr : Nat → BitVec 64} {N cut : Nat} {d0 d : DataMem} {st1 : Builder}
    {fp' : Option (BitVec 64 × Nat)} (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hN : st1.numLeaves = st.numLeaves) (hc : st1.cut = st.cut) (hgrow : Builder.Grows st st1)
    (hB : BuilderAt d (reg m0 .rdi) lanes st1 np up ups fp')
    (hkeep : ∀ a, Xn m0 st np up ups a → ¬BuilderWrites (reg m0 .rdi) np up ups st1 a →
      d.get? a = m0.dmem.get? a)
    (hrep : RepMem np uptr N cut d0 m0.dmem st) (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j]) :
    RepMem np uptr N cut d0 d st1 := by
  obtain ⟨-, ⟨K, hNK, -⟩, -⟩ := apre_b h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hnodes, -, -, hlen, hcs, -⟩ := hB
  obtain rfl : N = st.numLeaves := hrep.numLeaves_eq.symm
  obtain rfl : cut = st.cut := hrep.cut_eq.symm
  refine ⟨hN, hc, fun j i hin k hk => ?_, fun j u hin k hk => ?_⟩
  · -- a node from the cut up
    obtain ⟨hcj, hjl, hiw⟩ := hin
    have hjK : j ≤ K := by rw [hNK, Nat.log2_two_pow] at hjl; exact hjl
    have hiK : i < 2 ^ (K - j) := by rw [hNK, shift_pow hjK] at hiw; exact hiw
    rw [nodeAddr_eq np hcj]
    generalize hidx : flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i = idx
    rcases hv : st1.nodes j i with _ | v
    · -- unwritten: not written before either, and its slot left alone
      have hv0 : st.nodes j i = none := by
        rcases h0 : st.nodes j i with _ | v0
        · rfl
        · have := hgrow j i (by rw [Builder.Written, h0]; rfl)
          rw [Builder.Written, hv] at this; cases this
      have hr := hrep.nodes_eq j i ⟨hcj, hjl, hiw⟩ k hk
      rw [hv0, nodeAddr_eq np hcj, hidx] at hr
      dsimp only at hr ⊢
      rw [← hr]
      obtain ⟨b1, b2⟩ := slot_bounds (K := K) (c := st.cut) hcj hjK hiK
      rw [← hNK, hidx] at b1 b2
      have hL : (2 * st.numLeaves) >>> st.cut - 1 = 2 ^ (K + 1 - st.cut) - 1 := by
        rw [hNK, show 2 * 2 ^ K = 2 ^ (K + 1) by rw [Nat.pow_succ]; omega, shift_pow (by omega)]
      have hpos : 0 < 2 ^ (K - j) := Nat.two_pow_pos _
      obtain ⟨hout, hnwO, hO, -, -, hapC⟩ := out_facts h (o := idx) (n := 1) (by decide) (by rw [hL]; omega)
      have hin : InRange (np + BitVec.ofNat 64 (32 * idx)) (32 * 1) (off np (32 * idx) + BitVec.ofNat 64 k) :=
        ProverAsm.Runtime.inRange_add (by omega)
      refine hkeep _ (hO _ hin).2.1 fun hw => ?_
      rcases hw with ⟨j', i', hcj', hjl', hiw', hs', hin'⟩ | ⟨r, hr', hin'⟩
      · -- another written node's slot: the same node
        rw [hc] at hcj' hin'
        rw [hN] at hjl' hin'
        simp only [Builder.width, hN] at hiw'
        have hjK' : j' ≤ K := by rw [hNK, Nat.log2_two_pow] at hjl'; exact hjl'
        have hiK' : i' < 2 ^ (K - j') := by rw [hNK, shift_pow hjK'] at hiw'; exact hiw'
        obtain ⟨b1', b2'⟩ := slot_bounds (K := K) (c := st.cut) hcj' hjK' hiK'
        rw [← hNK] at b1' b2'
        generalize hidx' : flatStart st.numLeaves j' - flatStart st.numLeaves st.cut + i' = idx' at b1' b2' hin'
        have hnwN := (apre_b h).2.2.2.2.2.2.2.2.2.2.1
        unfold NoWrap at hnwN hnwO
        rw [hL] at hnwN
        unfold off at hin'
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          show np + BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 k = np + BitVec.ofNat 64 (32 * idx + k) by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add], toNat_add_ofNat _ _ (by omega)] at hin'
        have heq : idx = idx' := by omega
        rw [← hidx, ← hidx', hNK] at heq
        obtain ⟨rfl, rfl⟩ := slot_inj hcj hjK hiK hcj' hjK' hiK' heq
        rw [hv] at hs'; cases hs'
      · -- the counters
        rw [builderRegions_congr _ _ _ _ _ hN hc] at hr'
        have hnr := (aRs_off h (mem_aRs_of_tail (xs := xs)
          (mem_tail_of_none (fp := fp) (List.mem_of_mem_tail hr')))).1.1
        obtain ⟨t, ht, he⟩ := addr_of_range ((inRange_iff hnr).mp hin').1 ((inRange_iff hnr).mp hin').2
        exact not_inRange_of_apart hnr hnwO (apart_symm (hapC r hr')) ht (he ▸ hin)
    · -- written: in its slot
      have hb := hnodes j i v (by rw [hc]; exact hcj) (by rw [hN]; exact hjl)
        (by simp only [Builder.width, hN]; exact hiw) hv
      rw [hN, hc, hidx] at hb
      dsimp only
      rw [hb k (by rw [length_digestBytes]; exact hk), site_digestBytes v hk,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_digestBytes]; exact hk),
        Option.getD_some]
  · -- a unit's counter
    obtain ⟨hjl, hu⟩ := hin
    have hj : j < ups.length := by rw [hlen, hN]; omega
    obtain ⟨-, -, cu⟩ := hcs j hj
    have hu' : u < Contract.Commit.Merkle.unitCount st1 j := by
      simp only [Contract.Commit.Merkle.unitCount, Builder.width, hN, show unitNodes = unitSize from rfl]; exact hu
    have := usizeAt_byte (cu u hu') hk
    unfold unitAddr
    rw [huptr j hj]
    exact this

/-- **Memory represents the block's hashed builder**: `absorb`'s entry memory represents `st`, `d` holds
`hashedSt st first xs`, and each byte of the nodes and the counters that the hashed builder does not write is in `d` as
at the entry (`hkeep`). -/
theorem repMem_hashed {uptr : Nat → BitVec 64} {N cut : Nat} {d0 d : DataMem} {fp' : Option (BitVec 64 × Nat)}
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {g : Nat → BitVec 64} (hsh : Shape st xs g)
    (hbl : Block st first g) (hB : BuilderAt d (reg m0 .rdi) lanes (hashedSt st first xs) np up ups fp')
    (hkeep : ∀ a, Xn m0 st np up ups a → ¬BuilderWrites (reg m0 .rdi) np up ups (hashedSt st first xs) a →
      d.get? a = m0.dmem.get? a)
    (hrep : RepMem np uptr N cut d0 m0.dmem st) (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j]) :
    RepMem np uptr N cut d0 d (hashedSt st first xs) :=
  repMem_of_writes h (hashedSt_numLeaves st first xs) (hashedSt_cut st first xs)
    (grows_hashed hsh hbl (apre_flags h).1) hB hkeep hrep huptr

end

end

end ProverAsm.Commit.X64.Absorb

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn)
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn)
open ProverAsm.Commit.X64.Finish (AtF)
open LeanVM.Parameters

@[expose] public section

/-- **At `complete`'s first `lock xadd`, the call's entry memory represents the block's hashed builder**, if `absorb`'s
entry memory represents `st`. -/
theorem XaddCall.repMem [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
    {m0 : MachineData} {kq Sc S0 : Nat} {Ret : MachineState → Prop} {c : Complete.Call} {s : MachineState}
    (hx : XaddCall kq Sc S0 m0 st np up ups first xs Ret c s)
    (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) {g : Nat → BitVec 64} (hsh : Absorb.Shape st xs g)
    (hbk : Absorb.Block st first g) {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem}
    (hrep : RepMem np uptr N cut d0 m0.dmem st) (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j]) :
    RepMem np uptr N cut d0 c.m0.dmem (Absorb.hashedSt st first xs) := by
  have hB := hx.pre.b
  rw [hx.p_eq, hx.st_eq, hx.np_eq, hx.up_eq, hx.ups_eq] at hB
  exact Absorb.repMem_hashed h hsh hbk hB hx.keep hrep huptr

/-- **From the claimed block to `complete`'s first `lock xadd`, with the model's memory** (`cS_to_xaddIn`): if
`absorb`'s entry memory represents `st`, memory at `complete`'s entry represents the block's hashed builder. -/
theorem cS_to_xaddRep [Host] {rt rt' : Runtime} {S : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
    {m0 : MachineData} {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : Absorb.HashedOk st first xs)
    (hS : Absorb.fsz ≤ S) {Sl Sc S0 : Nat} (hbl : rt'.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ S) (hSc : Sc + Absorb.fsz ≤ S)
    (hb : rt'.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, segRd S m0 st np up ups first xs q → Rd q)
    (hWr : ∀ q, segWr S m0 st np q → Wr q) {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem}
    (hrep : RepMem np uptr N cut d0 m0.dmem st) (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j])
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cS
      (Absorb.PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0
        (rtRel σ0.own)) :
    let Ret := fun s : MachineState ↦ ∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
      (Absorb.PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s
        (rtRel σ0.own)
    Eventually (step0In Host.exe rt' Rd Wr) (fun s ↦ AtStop s ∨ Ret s ∨
      ∃ c : Complete.Call, XaddCall kq Sc S0 m0 st np up ups first xs Ret c s ∧
        RepMem np uptr N cut d0 c.m0.dmem (Absorb.hashedSt st first xs)) s0 := by
  intro Ret
  obtain ⟨-, -, -, hsh, hbk, -⟩ := hA.p
  refine Eventually.monoR (cS_to_xaddIn hpa hpq h hC hS hbl hleaf hSl hSc hb hHM hS0 hRd hWr hA) fun s hs ↦ ?_
  rcases hs with hs | hs | ⟨c, hx⟩
  · exact .inl hs
  · exact .inr (.inl hs)
  · exact .inr (.inr ⟨c, hx, hx.repMem h hsh hbk hrep huptr⟩)

end

#guard_axioms Absorb.grows_hashed
#guard_axioms Absorb.repMem_of_writes
#guard_axioms Absorb.repMem_hashed
#guard_axioms XaddCall.repMem
#guard_axioms cS_to_xaddRep

end ProverAsm.Commit.X64.Keep
