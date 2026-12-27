module

public import ProverAsm.Commit.X64.Absorb.CX
public import ProverAsm.Commit.X64.Absorb.AW
public import ProverAsm.Commit.X64.LeafHash.Outer
public import ProverAsm.Commit.X64.Keep.SegAbsorb
public import ProverAsm.Commit.X64.Keep.SegSwap
import all ProverAsm.Commit.X64.Absorb.CX
import all ProverAsm.Commit.X64.LeafHash.Outer

/-!
# From the claimed block to `complete`'s first `lock xadd`, two parts with confined accesses

`absorb` has claimed its block and is at `Absorb.cS`. It hashes the block's rows, calls `complete`, and `complete` gets
to its first `lock xadd`. `cS_to_xadd` proves this run in `step1`. This file confines the steps (`step0In`) of its
first and its last part.

The sets, for `absorb` entered at `m0` with `S` bytes of stack, a block of `n` rows from row `first`:

- `Absorb.blockWr`: the stack, and the block's digests at the level `cut` of the tree: `32 * (n >> cut)` bytes from
  `32 * (first >> cut)` in the nodes' buffer. In an uncut tree these are the block's `n` leaf digests. A cut tree has
  its leaf digests on the stack only.
- `Absorb.blockRd`: `blockWr`, the builder's header, the rows, the tables, the GOT slots of `memset` and `memcpy`.
- `segWr`: the stack and the whole nodes' buffer, since `completeWr` holds the whole buffer. `segRd`: `segWr`, `blockRd`
  and the outer box of the counters. `blockWr_seg`: `blockWr` is in `segWr`.

The runs:

- `Absorb.cS_walkR`: from `cS` to a stop, to the call of `LeafHasher::hash` (uncut tree), or to the division of the
  rows' bytes (cut tree). The steps write the stack alone.
- `Absorb.cS_leavesIn`: in an uncut tree, the run then goes through `LeafHasher::hash` to its return, within `blockRd`
  and `blockWr` (`Absorb.leaf_sets`).
- `into_to_xaddIn`: from `complete`'s entry (`Absorb.IntoTree`) to a stop, to the return of `complete`, or to the
  `lock xadd` (`AtXadd`), within `segRd` and `segWr`.

The run between the two parts, to `complete`'s entry, is not in this file. `Keep/SegLeavesInto.lean` confines it for an
uncut tree and `Keep/SegCutTree.lean` for both.

`AtXadd` names the call's builder, the block's hashed builder, and the bytes that are as at `absorb`'s entry.
`Keep/HashedMem.lean` derives from it that memory at `complete`'s entry represents that builder.

Not here: the `lock xadd` itself and the model's state.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (df_leaf)
open ProverAsm.Statement (tableRegions)
open ProverAsm.Statement.Keccak (LeafHashPre LeafHashPost leafHashStack leafHashSym hashManyTables)
open LeanVM.Parameters

@[expose] public section

/-! ## The sets of the block's leaves -/

/-- **What `absorb`, entered at `m0`, writes from `cS` to its call of `complete`**: its stack and return address, and
the block's digests at the level `cut` of the tree. -/
def blockWr (S : Nat) (m0 : MachineData) (st : Builder) (np : BitVec 64) (first : Nat) (xs : List K)
    (q : BitVec 64) : Prop :=
  scratchRet m0 S q ∨ InRange (np + BitVec.ofNat 64 (32 * (first >>> st.cut)))
    (32 * ((rowsOf st.leaves.rowBytes xs).length >>> st.cut)) q

/-- **What it reads there**: what it writes, the builder's header, the rows, the tables, and the GOT slots of `memset`
and `memcpy`. -/
def blockRd [Kraken.Labels] (S : Nat) (m0 : MachineData) (st : Builder) (np : BitVec 64) (first : Nat) (xs : List K)
    (q : BitVec 64) : Prop :=
  blockWr S m0 st np first xs q ∨ InRange (reg m0 .rdi) builderBytes q ∨ InRange (reg m0 .rdx) (8 * xs.length) q ∨
    (∃ t ∈ tableRegions absorbTables, InRange t.1 t.2 q) ∨ InRange (gotAddr "memset") 8 q ∨
    InRange (gotAddr "memcpy") 8 q

/-- **The arguments of the uncut tree's call of `LeafHasher::hash`**, entered at `m`: the hasher (the builder), the
rows, the block's leaves in the nodes' buffer, their count. -/
def LeafArgs (m0 : MachineData) (st : Builder) (np : BitVec 64) (first : Nat) (xs : List K) (m : MachineData) : Prop :=
  rspOf m = rspOf m0 - BitVec.ofNat 64 fsz ∧ reg m .rdi = reg m0 .rdi ∧ reg m .rsi = reg m0 .rdx ∧
    (reg m .rdx).toNat = 8 * xs.length ∧ reg m .rcx = np + BitVec.ofNat 64 (32 * first) ∧
    (reg m .r8).toNat = (rowsOf st.leaves.rowBytes xs).length

/-- **At the cut tree's division** of the rows' bytes by the chunk's, 32-bit or 64-bit, with the walk's state. -/
def AtDiv [Host] (k : Nat) (g : Nat → BitVec 64) (s0 s : MachineState) : Prop :=
  (Match (cS.envAt k g s0.data) wS.S2 s.data ∧ s.pc = Host.addrOf (k + 155)) ∨
    (Match (cS.envAt k g s0.data) wS.S3 s.data ∧ s.pc = Host.addrOf (k + 116))

/-- The walks re-run with the builder and `memcpy`'s slot read-only have the same leaves: they store to neither. -/
theorem wSRo : runRo code (jumpTable code) cuts cS.i cS.S [1, 2] = run code (jumpTable code) cuts cS.i cS.S := by
  rw [wS]; decide +kernel
theorem wSP313Ro : runRo code (jumpTable code) cuts 313 wS.S1 [1, 2] =
    run code (jumpTable code) cuts 313 wS.S1 := by
  rw [wSP313]; decide +kernel

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {st : Builder} {np : BitVec 64} {first : Nat}
  {xs : List K} {m0 : MachineData}

/-- `absorb`'s own reads are among the block's. -/
theorem leadRd_block {q : BitVec 64} (hq : leadRd S m0 q) : blockRd S m0 st np first xs q := by
  rcases hq with hq | hq | hq
  · exact .inl (.inl hq)
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inr (.inr (.inr hq))))

/-- **The accesses of `LeafHasher::hash` are the block's**, called by `absorb` in an uncut tree. -/
theorem leaf_sets (hrt : RtPre rt S σ0 m0) {Sl : Nat} (hSl : leafHashStack Sl + fsz ≤ S) (hcut : st.cut = 0)
    {m : MachineData} (ha : LeafArgs m0 st np first xs m) :
    (∀ q, LeafHash.leafHashWr Sl m q → blockWr S m0 st np first xs q) ∧
      ∀ q, LeafHash.leafHashRd Sl m q → blockRd S m0 st np first xs q := by
  obtain ⟨hrsp, hrdi, hrsi, hrdx, hrcx, hr8⟩ := ha
  have hW : ∀ q, LeafHash.leafHashWr Sl m q → blockWr S m0 st np first xs q := fun q hq ↦ by
    rcases hq with hq | hq
    · exact .inl (callee_stack hrt hSl hrsp hq).1
    · refine .inr ?_
      rw [hrcx, hr8] at hq
      rwa [hcut, Nat.shiftRight_zero, Nat.shiftRight_zero]
  refine ⟨hW, fun q hq ↦ ?_⟩
  rcases hq with hq | hq | hq | ⟨t, ht, hq⟩ | hq | hq
  · exact .inl (hW q hq)
  · rw [hrdi] at hq
    exact .inr (.inl (ProverAsm.Runtime.MerkleInst.inRange_mono hq (by decide)))
  · rw [hrsi, hrdx] at hq
    exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr (.inl ⟨t, List.mem_cons_of_mem _ ht, hq⟩)))
  · exact .inr (.inr (.inr (.inr (.inl hq))))
  · exact .inr (.inr (.inr (.inr (.inr hq))))

end

/-! ## The run through the uncut tree's leaves -/

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **`LeafHasher::hash`'s confined contract as a call of a caller's run** within `Rd` and `Wr`, which hold its
accesses. -/
theorem leafHash_specR {rt' : Runtime} {Rd Wr : BitVec 64 → Prop} {Sl : Nat} (h : LeafHash.LeafHashSpecIn Sl)
    (hb : rt'.budget ≤ Sl) :
    SpecR (step0In Host.exe rt' Rd Wr) (Kraken.label! leafHashSym)
      (fun m ↦ LeafHashPre Sl m ∧ (∀ q, LeafHash.leafHashRd Sl m q → Rd q) ∧ ∀ q, LeafHash.leafHashWr Sl m q → Wr q)
      (LeafHashPost Sl) :=
  fun m ⟨hpre, hRd, hWr⟩ ↦
    Eventually.of_imp (fun _ _ h ↦ ProverAsm.Keccak.X64.step0In_mono hRd hWr h) (h rt' hb m hpre)

/-- **From `cS`**, writing the stack alone: to a stop, in an uncut tree to the call of `LeafHasher::hash`, in a cut
tree to the division, under any step relation that takes `absorb`'s own steps (`LiftL`). -/
theorem cS_walkR {tr : MachineState → (MachineState → Prop) → Prop} (hlift : LiftL S m0 tr)
    (hp : NativeRustcX64.Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0 (rtRel σ0.own)) :
    Eventually tr (fun s ↦ AtStop s ∨
      (st.cut = 0 ∧ Match (cS.envAt k g s0.data) wS.S0 s.data ∧ s.pc = Kraken.label! leafHashSym ∧
        retOf s.data = Host.addrOf (k + cU.i)) ∨
      (st.cut ≠ 0 ∧ AtDiv k g s0 s)) s0 := by
  have hrt := apre_rt h
  have hreg := rs3_regions (k := k) hA rfl rfl (d := s0.data)
  have hb1 : (cS.envAt k g s0.data).regions[1]? = some (reg m0 .rdi, 328) := by rw [hreg]; rfl
  have hDB : DirtyB fsz 328 288 312 cS = true := by decide
  have hnwP : (reg m0 .rdi).toNat + 328 ≤ 2 ^ 64 :=
    (aRs_off h (r := (reg m0 .rdi, builderBytes)) (by simp [aRs, builderRegions])).1.1
  obtain ⟨-, -, -, -, -, -, -, -, -, u320, -⟩ := apre_b h
  have l320 := load_mineB hrt hS hA hDB hb1 hnwP (o := 320) (by omega) (.inr (by omega)) u320
    (p_mine8 h (by omega))
  have hcut8 : st.cut ≤ 8 := (apre_flags h).1
  -- the cut's test
  have hcut0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 320 8) (.load 1 320 8)) (.lit 0)).eval
      (cS.envAt k g s0.data) = true → st.cut = 0 := fun hc ↦ by
    simp only [SBool.eval, Sym.eval] at hc
    rw [l320, and_self_apply, eq_apply, decide_eq_true_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
    omega
  have hcut1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 320 8) (.load 1 320 8)) (.lit 0)).eval
      (cS.envAt k g s0.data) = false → st.cut ≠ 0 := fun hc ↦ by
    simp only [SBool.eval, Sym.eval] at hc
    rw [l320, and_self_apply, eq_apply, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
    omega
  -- the walk stores to the frame alone
  have hsub : ∀ r ∈ cS.ro, r ∈ [1, 2] := by decide
  have hled := lead_in (A := cS) hrt hS hreg
  have hRd := hled.rdRo k s0.data
  have hWr := hled.wrRo k s0.data
  refine At2.walkRo hlift hp hA hsub hled (cuts := cuts) (jt := jumpTable code) (wSRo.trans wS)
    ⟨rfl, trivial, trivial, trivial, trivial⟩ ?_
  exact ⟨fun s ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (.inl ⟨hcut0 hc.1, hm, hpc.1, hpc.2⟩)),
    fun s ⟨hm, _, hpc⟩ ↦ (panic_walkRo hlift hp hA.wf wS_noRet hsub (wSP313Ro.trans wSP313) hpc hm hRd hWr).monoR
      fun _ h ↦ .inl ⟨_, by simp [stopEntries], h⟩,
    fun s ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (.inr ⟨hcut1 hc.2.2.1, .inl ⟨hm, hpc⟩⟩)),
    fun s ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (.inr ⟨hcut1 hc.2.2.1, .inr ⟨hm, hpc⟩⟩)), trivial⟩

/-- **At the uncut tree's call of `LeafHasher::hash`**: its arguments and its entry state, memory changed on the stack
alone since `cS`. -/
theorem leaf_call (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S) {Sl : Nat}
    (hSl : leafHashStack Sl + fsz ≤ S) {g : Nat → BitVec 64} {s0 s1 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0 (rtRel σ0.own))
    (hm : Match (cS.envAt k g s0.data) wS.S0 s1.data) (hcut : st.cut = 0) :
    LeafArgs m0 st np first xs s1.data ∧ LeafHashPre Sl s1.data ∧
      SameOutside s0.data.dmem s1.data.dmem (scratchRet m0 S) := by
  have hrt := apre_rt h
  obtain ⟨-, -, hdf, hsh, hbl, -, -⟩ := hA.p
  obtain ⟨-, h21, -, -, hmul, -⟩ := id hsh
  obtain ⟨hpow, -, -, hfn, -⟩ := id hbl
  obtain ⟨-, -, -, -, -, u248, u256, u264, -⟩ := apre_b h
  have hf4 : (g 4).toNat = first := by rw [show g 4 = reg m0 .rsi from hA.fixed.regs .rsi]; exact apre_first h
  have hreg := rs3_regions (k := k) hA rfl rfl (d := s0.data)
  have hb0' : (cS.envAt k g s0.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8) := by
    rw [hreg]; rfl
  have hb1 : (cS.envAt k g s0.data).regions[1]? = some (reg m0 .rdi, 328) := by rw [hreg]; rfl
  have hDB : DirtyB fsz 328 288 312 cS = true := by decide
  have hnwP : (reg m0 .rdi).toNat + 328 ≤ 2 ^ 64 :=
    (aRs_off h (r := (reg m0 .rdi, builderBytes)) (by simp [aRs, builderRegions])).1.1
  have hn0 : 0 < (g 20).toNat := by rw [hpow]; exact Nat.two_pow_pos _
  obtain ⟨hout, hnwO, hO, hapO, hoffO, -⟩ := out_facts h hn0 (leaves_fit h hcut hfn)
  generalize hout' : np + BitVec.ofNat 64 (32 * first) = out at hout hnwO hO hapO hoffO
  -- memory after the walk to the call
  have hleafS : SameOutside s0.data.dmem s1.data.dmem (scratchRet m0 S) := same_leaf hrt hS hA rfl hm eU_ww
  have hk1 : Kept s0.data.dmem s1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptOff σ0.own m0.dmem s1.data.dmem := hA.kept.off.trans_kept hk1
  have hmine : ∀ a, MineF σ0 S m0 (Xa m0 st np up ups fp) a → ¬InRange (off (reg m0 .rdi) 288) 24 a →
      s1.data.dmem.get? a = m0.dmem.get? a := fun a ha hno ↦
    (hleafS a ha.2.2.1).trans (mineB_kept hrt hS hA hDB ha fun hb ↦ hno (once_of_lt hnwP hb))
  -- the call's arguments
  have hrsp : rspOf s1.data = rspOf m0 - BitVec.ofNat 64 fsz := by
    rw [show rspOf s1.data = _ from hm.regs .rsp _ wS_call_regs.2.2.2.2.1]
    exact (eval_ptr hb0' 0).trans (BitVec.add_zero _)
  have hrdi : reg s1.data .rdi = reg m0 .rdi := by
    rw [show reg s1.data .rdi = _ from hm.regs .rdi _ wS_call_regs.1]
    exact (eval_ptr hb1 0).trans (BitVec.add_zero _)
  have hrsi : reg s1.data .rsi = reg m0 .rdx := by
    rw [show reg s1.data .rsi = _ from hm.regs .rsi _ wS_call_regs.2.1]
    exact hA.fixed.regs .rdx
  have hrdx : (reg s1.data .rdx).toNat = 8 * xs.length := by
    rw [show reg s1.data .rdx = _ from hm.regs .rdx _ wS_call_regs.2.2.1]
    exact h21
  have hr8 : (reg s1.data .r8).toNat = (g 20).toNat := by
    rw [show reg s1.data .r8 = _ from hm.regs .r8 _ wS_call_regs.2.2.2.1]
    rfl
  have hrcx : reg s1.data .rcx = out := by
    have l248 := load_mineB hrt hS hA hDB hb1 hnwP (o := 248) (by omega) (.inl (by omega)) u248
      (p_mine8 h (by omega))
    have l256 := load_mineB hrt hS hA hDB hb1 hnwP (o := 256) (by omega) (.inl (by omega)) u256
      (p_mine8 h (by omega))
    have l264 : (cS.envAt k g s0.data).load 1 264 1 = BitVec.ofNat 64 0 := by
      apply load_of_wordAt
      rw [Env.base_eq hb1]
      have hw := wordAt_of_usizeAt u264 (n := 1) (by omega) (by rw [hcut]; decide)
      rw [hcut] at hw
      exact hw.of_agree fun i hi ↦ by
        simp only [off]; rw [addr_add]
        exact mineB_kept hrt hS hA hDB (p_mine h (show 264 + i < 328 by omega))
          (builder_out hnwP (by omega) (by omega))
    rw [show reg s1.data .rcx = _ from hm.regs .rcx _ wS_call_regs.2.2.2.2.2]
    simp only [Sym.eval]
    rw [l248, l256, l264, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 np _) (BinOp.apply .shl .W64 (g 4) _) = _
    rw [rcx_cut0 _ _ _ (by rw [hf4]; omega), hf4, ← hout']
  refine ⟨⟨hrsp, hrdi, hrsi, hrdx, hrcx.trans hout'.symm, hr8.trans (rows_length hsh).symm⟩, ?_, hleafS⟩
  -- the entry state
  have hNmem : (np, 32 * ((2 * st.numLeaves) >>> st.cut - 1)) ∈
      (builderRegions (reg m0 .rdi) np up ups fp st).tail := by simp [builderRegions]
  have hNB := apre_nodes h
  unfold NodesBound at hNB
  have hlenN : 32 * first + 32 * (g 20).toNat ≤ 32 * ((2 * st.numLeaves) >>> st.cut - 1) := by
    rw [hcut, Nat.shiftRight_zero]; omega
  have hsubN : ∀ {b : BitVec 64} {m : Nat}, Apart np (32 * ((2 * st.numLeaves) >>> st.cut - 1)) b m →
      Apart out (32 * (g 20).toNat) b m := fun hap ↦ apart_sub hap (by rw [hout]; omega) (by rw [hout]; omega)
  have hBR : ∀ t ∈ hashManyTables, ((Kraken.label! t.1).toBitVec, t.2.length) ∈ tableRegions absorbTables :=
    fun t ht ↦ List.mem_map.mpr ⟨t, by unfold absorbTables; exact List.mem_cons_of_mem _ ht, rfl⟩
  exact leafPre h hSl ((df_leaf hm).trans hdf) hk0 hrsp hmine (o := 0) hrdi
    (by rw [hrsi, BitVec.add_zero]) hrdx (by omega) hmul.symm hrcx hr8 hn0 (by omega)
    (bufAt_callee hrt (by omega) hk0 hrsp (fun i hi ↦ by
      exact (hO _ (ProverAsm.Runtime.inRange_add (a := out) hi)).2.2.2.1)
      (fun i hi ↦ (hO _ (ProverAsm.Runtime.inRange_add (a := out) hi)).2.2.1) hoffO) hapO
    (hsubN (apart_symm ((aRs_pw h).1 _ (List.mem_of_mem_tail hNmem))))
    (fun t ht ↦ hsubN ((List.pairwise_append.mp (apre_regions h).2).2.2 _ (mem_aRs_of_tail hNmem) _ (hBR t ht)))
    (fun l hl ↦ apart_symm (hsubN (apart_symm (((apre_got h).1.1 l hl).2.2.2 _
      (mem_aRsP (mem_aRs_of_tail hNmem) (by dsimp only; omega))))))

/-- **From `cS` through the uncut tree's leaves, confined**: each step within `Rd` and `Wr`, which hold `blockRd` and
`blockWr`, the machine gets to a stop, or

- in an uncut tree, to the return of `LeafHasher::hash`, called at `m1` with the block's rows and leaves (`LeafArgs`),
  its contract's postcondition there;
- in a cut tree, to the division (`AtDiv`), with only the stack written.

`LeafHash.leaf_hash_specIn_placed` gives `hleaf`. The facts of the cut `cU` at the return are not here: `cU_leafR`
proves them. -/
theorem cS_leavesIn {rt' : Runtime} (hp : NativeRustcX64.Placed code k)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S) {Sl : Nat} (hb : rt'.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + fsz ≤ S) {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, blockRd S m0 st np first xs q → Rd q) (hWr : ∀ q, blockWr S m0 st np first xs q → Wr q)
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0 (rtRel σ0.own)) :
    Eventually (step0In Host.exe rt' Rd Wr) (fun s ↦ AtStop s ∨
      (st.cut = 0 ∧ ∃ m1, LeafArgs m0 st np first xs m1 ∧ LeafHashPre Sl m1 ∧
        SameOutside s0.data.dmem m1.dmem (scratchRet m0 S) ∧ retOf m1 = Host.addrOf (k + cU.i) ∧
        RetOf (LeafHashPost Sl) m1 s) ∨
      (st.cut ≠ 0 ∧ AtDiv k g s0 s)) s0 := by
  have hL : LiftL S m0 (step0In Host.exe rt' Rd Wr) := fun _ _ hs ↦ .inl (step1Acc_iff.mp
    (Kraken.Effects.AllAcc.mono (fun q hq ↦ hRd q (leadRd_block hq)) (fun q hq ↦ hWr q (.inl hq)) hs))
  refine (cS_walkR hL hp h hS hA).bindR fun s hs ↦ ?_
  rcases hs with hs | ⟨hcut, hm, hpc, hret⟩ | hs
  · exact .done _ (.inl hs)
  · obtain ⟨ha, hPc, hs⟩ := leaf_call h hS hSl hA hm hcut
    obtain ⟨hW, hR⟩ := leaf_sets (apre_rt h) hSl hcut ha
    obtain ⟨m1, pc⟩ := s
    replace hpc : pc = Kraken.label! leafHashSym := hpc
    subst hpc
    exact (leafHash_specR hleaf hb m1 ⟨hPc, fun q hq ↦ hRd q (hR q hq), fun q hq ↦ hWr q (hW q hq)⟩).monoR
      fun _ h2 ↦ .inr (.inl ⟨hcut, m1, ha, hPc, hs, hret, h2⟩)
  · exact .done _ (.inr (.inr hs))

end

end

end ProverAsm.Commit.X64.Absorb

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn)
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW blockRd blockWr)
open LeanVM.Parameters

@[expose] public section

/-! ## The sets up to the `lock xadd` -/

/-- **What `absorb`, entered at `m0`, writes from `cS` to `complete`'s first `lock xadd`**: its stack and return
address, and the nodes' buffer. -/
def segWr (S : Nat) (m0 : MachineData) (st : Builder) (np : BitVec 64) (q : BitVec 64) : Prop :=
  scratchRet m0 S q ∨ InRange np (32 * ((2 * st.numLeaves) >>> st.cut - 1)) q

/-- **What it reads there**: what it writes, the counters' outer box, and what the block's leaves read. -/
def segRd [Kraken.Labels] (S : Nat) (m0 : MachineData) (st : Builder) (np up : BitVec 64) (ups : List (BitVec 64))
    (first : Nat) (xs : List K) (q : BitVec 64) : Prop :=
  segWr S m0 st np q ∨ InRange up (16 * ups.length) q ∨ blockRd S m0 st np first xs q

/-- **The block's digests are in the nodes' buffer.** -/
theorem blockWr_seg [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
    {m0 : MachineData} (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {g : Nat → BitVec 64}
    (hsh : Absorb.Shape st xs g) (hbl : Absorb.Block st first g) {q : BitVec 64}
    (hq : blockWr S m0 st np first xs q) : segWr S m0 st np q := by
  rcases hq with hq | hq
  · exact .inl hq
  refine .inr ?_
  rw [Absorb.rows_length hsh] at hq
  obtain ⟨-, -, hle⟩ := Absorb.cut_args h hsh hbl
  obtain ⟨-, ⟨e, hN, -⟩, hcut, -, -, -, -, -, -, -, hnw, -⟩ := Absorb.apre_b h
  rw [hN, Nat.log2_two_pow] at hcut
  have h1 : (2 * st.numLeaves) >>> st.cut = 2 * (st.numLeaves >>> st.cut) := by
    rw [hN, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mul_div_assoc _ (Nat.pow_dvd_pow 2 hcut)]
  have h2 : 0 < st.numLeaves >>> st.cut := by
    rw [hN, Nat.shiftRight_eq_div_pow, Nat.pow_div hcut (by decide)]; exact Nat.two_pow_pos _
  refine InRange.of_off hnw ?_ hq
  rw [h1]
  generalize st.numLeaves >>> st.cut = w at hle h2 ⊢
  generalize first >>> st.cut = a at hle ⊢
  generalize (g 20).toNat >>> st.cut = b at hle ⊢
  omega

/-! ## From `complete`'s entry -/

/-- **The call `c` of `complete` is at its first `lock xadd`**: `complete` is placed at `kq`, with `Sc` bytes of stack
and `hash_many_from_state_uninit`'s `S0`, called from `absorb`, which was entered at `m0` for the block `xs` from row
`first` of the builder `st`. -/
structure XaddCall [Host] (kq Sc S0 : Nat) (m0 : MachineData) (st : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (first : Nat) (xs : List K) (Ret : MachineState → Prop) (c : Complete.Call)
    (s : MachineState) : Prop where
  stack_eq : c.S = Sc
  hashStack_eq : c.S0 = S0
  /-- The call's builder is the block's hashed builder. -/
  st_eq : c.st = Absorb.hashedSt st first xs
  /-- The call's group is the block's nodes of the cut. -/
  level_eq : c.level = st.cut
  first_eq : c.first = first >>> st.cut
  n_eq : c.n = (rowsOf st.leaves.rowBytes xs).length >>> st.cut
  /-- The builder is pinned to the one at the entry. -/
  pin_eq : c.pin = (· = c.st)
  p_eq : c.p = reg m0 .rdi
  np_eq : c.np = np
  up_eq : c.up = up
  ups_eq : c.ups = ups
  /-- The callee's stack is below `absorb`'s frame. -/
  rsp_eq : rspOf c.m0 = rspOf m0 - BitVec.ofNat 64 Absorb.fsz
  /-- At the call's entry, a byte of the nodes or the counters that the hashed builder does not write is as at `m0`. -/
  keep : ∀ a, Absorb.Xn m0 st np up ups a →
    ¬BuilderWrites (reg m0 .rdi) np up ups (Absorb.hashedSt st first xs) a → c.m0.dmem.get? a = m0.dmem.get? a
  pre : Complete.PreC c
  /-- Every return in the call's contract goes on in `Ret`. -/
  ret : ∀ s2, c.Done s2 → Ret s2
  /-- The group's ghosts `20`, `21`, `22` are the call's `n`, `level` and `first`. -/
  at_xadd : ∃ g', At2 kq c.m0 Complete.fsz c.Out c.Hx Complete.cX c.PX g' s ∧
    (g' 20).toNat = c.n ∧ (g' 21).toNat = c.level ∧ (g' 22).toNat = c.first

/-- **At `complete`'s first `lock xadd`**, in some call of `complete` from `absorb` (`XaddCall`). -/
def AtXadd [Host] (kq Sc S0 : Nat) (m0 : MachineData) (st : Builder) (np up : BitVec 64) (ups : List (BitVec 64))
    (first : Nat) (xs : List K) (Ret : MachineState → Prop) (s : MachineState) : Prop :=
  ∃ c : Complete.Call, XaddCall kq Sc S0 m0 st np up ups first xs Ret c s

section
variable [Host] {rt rt' : Runtime} {S : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {first : Nat} {xs : List K} {m0 : MachineData} {Rd Wr : BitVec 64 → Prop}

/-- **From `complete`'s entry to its first `lock xadd`, confined**: each step within `Rd` and `Wr`, which hold `segRd`
and `segWr`, the machine gets to a stop, to a return of `complete` (`Ret`), or to the `lock xadd`, which it has not
run. `HashMany.hash_many_specIn` gives `hHM`. -/
theorem into_to_xaddIn {kq : Nat} (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (hrt : RtPre rt S σ0 m0) {Sc S0 : Nat} (hSc : Sc + Absorb.fsz ≤ S) (hb : rt'.budget ≤ S0)
    (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    (hRd : ∀ q, segRd S m0 st np up ups first xs q → Rd q) (hWr : ∀ q, segWr S m0 st np q → Wr q)
    {Ret : MachineState → Prop} {s : MachineState} (hs : Absorb.IntoTree Sc 4 m0 st np up ups first xs Ret s) :
    Eventually (step0In Host.exe rt' Rd Wr)
      (fun s ↦ AtStop s ∨ Ret s ∨ AtXadd kq Sc S0 m0 st np up ups first xs Ret s) s := by
  obtain ⟨m, pc⟩ := s
  obtain ⟨hpc, hrsp, hrdi, hkeep, fp1, hP, hK⟩ := hs
  replace hpc : pc = Kraken.label! completeLabel := hpc
  let c : Complete.Call := ⟨Sc, S0, m, Absorb.hashedSt st first xs, np, up, ups, fp1, st.cut, first >>> st.cut,
    (rowsOf st.leaves.rowBytes xs).length >>> st.cut, (· = Absorb.hashedSt st first xs)⟩
  have hp : Complete.Pre c := Complete.Pre.of hP hS0 rfl
  -- the accesses of `complete`
  have hW : ∀ q, Complete.completeWr c q → segWr S m0 st np q := fun q hq ↦ by
    rcases hq with hq | hq
    · exact .inl (Finish.callee_stack hrt hSc hrsp hq).1
    · replace hq : InRange np (32 * ((2 * (Absorb.hashedSt st first xs).numLeaves) >>>
        (Absorb.hashedSt st first xs).cut - 1)) q := hq
      rw [Absorb.hashedSt_numLeaves, Absorb.hashedSt_cut] at hq
      exact .inr hq
  have hR : ∀ q, Complete.completeRd c q → Rd q := fun q hq ↦ hRd q (by
    rcases hq with hq | hq | hq | hq | hq
    · exact .inl (hW q hq)
    · replace hq : InRange (reg m .rdi) builderBytes q := hq
      rw [hrdi] at hq
      exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inr (.inr (.inr (.inl hq)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr hq)))))))
  have hW' : ∀ q, Complete.completeWr c q → Wr q := fun q hq ↦ hWr q (hW q hq)
  have hl : Kraken.label! completeLabel = Host.addrOf (kq + 0) := hpq.label (j := 0) rfl
  have hdone : ∀ s2, c.Done s2 → Ret s2 := fun s2 h ↦ hK s2 h.1 h.2.1 h.2.2.1
  rw [hpc, hl, Nat.add_zero]
  refine (Complete.entry_stepR (Complete.lift_step0In hR hW') hpq hp).bindR fun s hs ↦ ?_
  have hx : ∀ j, j ≠ 5 → ∀ g s, At2 kq c.m0 Complete.fsz c.Out c.Hx (Complete.node j) (Complete.fact c j) g s →
      (j ≤ 4 → (g 20).toNat = c.n ∧ (g 21).toNat = c.level ∧ (g 22).toNat = c.first) →
      Eventually (step0In Host.exe rt' Rd Wr)
        (fun s ↦ AtStop s ∨ Ret s ∨ AtXadd kq Sc S0 m0 st np up ups first xs Ret s) s :=
    fun j hj g s hA hg ↦ (to_xaddIn hR hW' hpq hp.toPreC ⟨hb, hHM⟩ hj hA).monoR fun s h ↦ by
      rcases h with h | h | h
      · exact .inr (.inl (hdone s h.2))
      · exact .inl h
      · obtain ⟨g', hX, hj4, h20, h21, -, h22⟩ := h
        obtain ⟨e20, e21, e22⟩ := hg hj4
        exact .inr (.inr ⟨c, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrdi, rfl, rfl, rfl, hrsp, hkeep, hp.toPreC, hdone,
          g', hX, by rw [h20]; exact e20, by rw [h21]; exact e21, by rw [h22]; exact e22⟩)
  rcases hs with ⟨g, hA, hg⟩ | ⟨g, hA⟩
  · exact hx 0 (by decide) g s hA fun _ ↦ hg
  · exact hx 6 (by decide) g s hA (by omega)

end

end

#guard_axioms Absorb.leaf_sets
#guard_axioms Absorb.cS_walkR
#guard_axioms Absorb.cS_leavesIn
#guard_axioms blockWr_seg
#guard_axioms into_to_xaddIn

end ProverAsm.Commit.X64.Keep
