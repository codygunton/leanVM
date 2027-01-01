module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.Stat.Io
public import ProverAsm.Runtime.X64.Topology.PerfCores.ScanKit
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.ScanKit
public meta import ProverAsm.Runtime.X64.Topology.Stat.State
public import Bridge.ProverX64V3Clmul.Code.Runtime.CStrOpen
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.CStrOpen
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
import all Kraken.X64.Semantics

/-!
# `run_with_cstr_allocating::<File>` meets its contract

It copies the path with `CString::new`, calls `open_c` (`OpenCSpec`, a hypothesis) and frees the copy, a block of at
least 385 bytes: `free` is always its last call. It writes no static itself; `open_c` writes `OS_FUNCTIONS`.

## The walks

The frame is 80 bytes, the result of `CString::new` at `8`. The cuts are the calls' returns, `12` and `29`, and `25`,
where the code reads the options' address (`w25` reads only).
-/

namespace ProverAsm.Runtime.Topo.Stat.CStrOpen

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Spawn (Fn env Wins LimIn frm Wr ptr_frm frm_top wins_nil wins_one got_slot apart_got
  at0 offBlks_nil)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped
  not_isNone_of_isSome)
open ProverX64V3Clmul.Runtime.CStrOpen (code jumpTargets)

@[expose] public section

/-- A walk's state: the frame, the result, `OS_FUNCTIONS`, the copy's first byte if `win`, `free`'s GOT slot. -/
def cutO (win : List Nat) (regs : List (Reg64 × Sym)) (kn : List Write := []) : SState :=
  { init (([88, 16, 8] ++ win) ++ [8]) regs [(gotLabel "free", 3 + win.length)] with
    known := kn ++ [⟨3 + win.length, 0, 8, .label "free"⟩], roRegions := [3 + win.length] }

/-- The body's registers. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72), (.r14, .ptr 1 0)]

/-- `CString::new`'s result: the copy, or the error. -/
def okK : List Write := [⟨0, 8, 8, .lit 18446744073709551615⟩, ⟨0, 16, 8, .var 1⟩, ⟨0, 24, 8, .var 2⟩]
@[inherit_doc okK]
def errK : List Write := [⟨0, 8, 8, .var 2⟩, ⟨0, 16, 8, .var 1⟩]

/-- The options' address. -/
def optS : SState := PerfCores.roS [8] [] [] [(.reg .r15, 0, 0)] []

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets [] 0 (cutO [] [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0)])
sym_walk w12 := run code jumpTargets [25] 12 (cutO [] body okK)
sym_walk w12e := run code jumpTargets [22] 12 (cutO [] body errK)
sym_walk w25 := run code jumpTargets [26] 25 optS
sym_walk w26 := run code jumpTargets [] 26 (cutO [] body)
sym_walk w29 := run code jumpTargets [] 29 (cutO [1] (body ++ [(.rbx, .ptr 3 0)]))

@[expose] public section

/-- The result, and what `open_c` writes. -/
abbrev wsO [Kraken.Labels] (m0 : MachineData) : List Blk := [(reg m0 .rdi, 16), (osF, 8)]

/-- `free`'s slot. -/
abbrev rsO [Kraken.Labels] : List Blk := [(gotAddr "free", 8)]

/-- The pushed registers, and the callee-saved one the code leaves alone. -/
def pu : List (Reg64 × Nat) := [(.rbx, 40), (.r12, 48), (.r14, 56), (.r15, 64), (.rbp, 72)]
@[inherit_doc pu]
def cs : List Reg64 := [.r13]

/-- The number of bytes of the path. -/
abbrev len (m0 : MachineData) : Nat := (reg m0 .rdx).toNat

/-- The copy's block. -/
abbrev blk (m0 : MachineData) (q : BitVec 64) : List Blk := [(q, len m0 + 1)]

/-- The variables: the copy's address and its capacity. -/
def vo (a b : BitVec 64) : Nat → BitVec 64
  | 1 => a
  | _ => b

/-- What the registers hold through the body, and with the copy. -/
def kr0 (m0 : MachineData) : List (Reg64 × BitVec 64) :=
  [(.rbp, frm 80 m0 + BitVec.ofNat 64 72), (.r14, reg m0 .rdi)]
@[inherit_doc kr0]
def krc (m0 : MachineData) (q : BitVec 64) : List (Reg64 × BitVec 64) :=
  [(.rbx, q), (.r12, BitVec.ofNat 64 (len m0 + 1))]

/-- **A state of the body.** -/
abbrev M [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (d : Nat) (σ : RtState)
    (L : List Blk) (kr : List (Reg64 × BitVec 64)) (m : MachineData) : Prop :=
  Md rt S 80 σ0 [] (wsO m0) σ0.live m0 pu cs d σ L (kr0 m0 ++ kr) m

/-- The contract's precondition. -/
structure Entry [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb a : BitVec 64) (m0 : MachineData) :
    Prop where
  io : IoOk rt S σ0 tb [] m0
  out : OutN σ0 S tb m0 (reg m0 .rdi) 16
  big : 384 ≤ len m0
  src : CallerBytes σ0 S m0 (reg m0 .rsi) (len m0)
  cell : CallerBytes σ0 S m0 (reg m0 .rcx) 8
  cellA : Apart (reg m0 .rdi) 16 (reg m0 .rcx) 8
  cellN : OffNamed tb (reg m0 .rcx) 8
  cellW : WordAt m0.dmem (reg m0 .rcx) 8 a.toNat
  opts : OptsOk σ0 S tb m0 a (reg m0 .rdi)

/-- What the function's run reaches. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ',
    Eff rt S σ0 σ' (fun p ↦ InRange (reg m0 .rdi) 16 p ∨ OsfG p) [] [] m0 st.data ∧
      FileRes st.data.dmem (reg m0 .rdi)) ∨ TopoOut rt st

/-- The environment of a walk. -/
abbrev EO [Kraken.Labels] (m0 : MachineData) (wins : List Blk) (a b ret : BitVec 64) (m : MachineData) : Env :=
  env 80 (wsO m0) wins rsO m0 (vo a b) ret m

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S0 : Nat} {σ0 σ : RtState} {tb a : BitVec 64} {m0 m m1 : MachineData}
  {L : List Blk} {kr : List (Reg64 × BitVec 64)} {ret x y q p : BitVec 64} {wins : List Blk}

theorem ws_named (he : Entry rt S σ0 tb a m0) (h : InBlks (wsO m0) p) : ¬ Named tb p ∨ IoG p := by
  rcases inBlks_cons h with h | h
  · obtain ⟨i, hi, rfl⟩ := inRange_off h
    exact .inl (he.out.2 i hi)
  · exact .inr (.inl (inBlks_single.mp h))

theorem Entry.fn (he : Entry rt S σ0 tb a m0) (hS : 80 ≤ S) : Fn rt S 80 σ0 [] (wsO m0) rsO m0 := by
  obtain ⟨h1, -, -⟩ := io_ws he.io
  have hg := (got_slot he.io.1 (l := "free") (by simp [runtimeSyms])).2.1
  refine ⟨he.io.1, hS, fun w hw ↦ ?_, List.pairwise_pair.mpr ?_, fun r hr ↦ ?_, fun w hw r hr ↦ ?_⟩
  · simp only [wsO, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨he.out.1, Nat.zero_lt_succ _, offBlks_nil⟩
    · exact ⟨h1, Nat.zero_lt_succ _, offBlks_nil⟩
  · exact apart_of_off (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) he.out.1.1.2.1 h1.1.2.1 fun i hi hp ↦
      he.out.2 i hi (.inr (.inl ⟨_, List.mem_append_left _ osF_mem, hp⟩))
  · rw [List.mem_singleton] at hr
    subst hr
    exact ⟨hg, Nat.zero_lt_succ _, offBlks_nil⟩
  · rw [List.mem_singleton] at hr
    subst hr
    simp only [wsO, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact apart_got he.out.1 (Nat.zero_lt_succ _) hg (by simp [runtimeSyms])
    · exact apart_got h1 (Nat.zero_lt_succ _) hg (by simp [runtimeSyms])

/-- **A walk's state**: with the copy's first byte, or without. -/
theorem cutO_ok (he : Entry rt S σ0 tb a m0) (hS : 80 ≤ S) (hB : Body rt σ0 [] (Wr S (wsO m0) m0) σ0.live m0 σ L m)
    {win : Option Blk} {regs : List (Reg64 × Sym)} {kn : List Write}
    (hr : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (EO m0 win.toList x y ret m)) regs)
    (hk : AllOf (fun w ↦ ∃ (b : BitVec 64) (v : BitVec 64), (EO m0 win.toList x y ret m).base w.r = b ∧
      w.v.eval (EO m0 win.toList x y ret m) = v ∧ WordAt m.dmem (b + BitVec.ofNat 64 w.off) w.n v.toNat) kn) :
    Match (EO m0 win.toList x y ret m) (cutO (win.toList.map (·.2)) regs kn) m := by
  have g := (he.fn hS).rs_word hB (r := (gotAddr "free", 8)) (by simp) (o := 0) (by simp)
    (at0 (got_slot he.io.1 (l := "free") (by simp [runtimeSyms])).1)
  rcases win with _ | w
  · exact Spawn.cut_match rfl ⟨rfl, rfl, rfl, rfl, trivial⟩ hr ⟨rfl, trivial⟩ trivial trivial
      (allOf_append hk ⟨⟨_, _, rfl, rfl, g⟩, trivial⟩)
  · exact Spawn.cut_match rfl ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ hr ⟨rfl, trivial⟩ trivial trivial
      (allOf_append hk ⟨⟨_, _, rfl, rfl, g⟩, trivial⟩)

/-- The body's registers, as a walk has them. -/
theorem body_ok (hM : M rt S σ0 m0 8 σ L kr m) :
    AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (EO m0 wins x y ret m)) body :=
  ⟨hM.rsp.trans (ptr_frm 8).symm, hM.kr.1.trans (ptr_frm 72).symm, hM.kr.2.1.trans (BitVec.add_zero _).symm, trivial⟩

/-- **The caller's bytes that the function only reads** are as they were. -/
theorem same_at (he : Entry rt S σ0 tb a m0) (hB : Body rt σ0 [] (Wr S (wsO m0) m0) σ0.live m0 σ L m) {n : Nat}
    (hc : CallerBytes σ0 S m0 p n) (hn : OffNamed tb p n) (ha : Apart (reg m0 .rdi) 16 p n) {i : Nat} (hi : i < n) :
    m.dmem.get? (p + BitVec.ofNat 64 i) = m0.dmem.get? (p + BitVec.ofNat 64 i) := by
  refine hB.get_eq (not_zone hc (fun _ _ ↦ not_inBlks_nil) i hi) fun hw ↦ ?_
  rcases hw with hw | hw
  · exact (hc.2.2 i hi).2 (Spawn.scratch_ret he.io.1.1.1.1 hw)
  · rcases inBlks_cons hw with hw | hw
    · exact not_inRange_of_apart he.out.1.1.2.1 hc.2.1 ha hw (inRange_at hc.2.1 hi)
    · exact hn i hi (.inr (.inl ⟨_, List.mem_append_left _ osF_mem, inBlks_single.mp hw⟩))

/-- A byte of the function's zone has no name: a new block is apart from the image. -/
theorem zone_named (he : Entry rt S σ0 tb a m0) (hz : Zone σ0 [] m0 p) : ¬ Named tb p := fun hp ↦ by
  obtain ⟨h1, -, h3⟩ := he.io.2.1.named hp
  rcases hz with hz | hz | hz
  · exact h3 hz
  · exact not_isNone_of_isSome h1 hz
  · exact not_inBlks_nil hz

/-- **The options at the call of `open_c`.** -/
theorem opts_ok (he : Entry rt S σ0 tb a m0) (hS : 80 + S0 ≤ S) (hM : M rt S σ0 m0 0 σ L kr m) :
    OptsOk σ S0 tb m a (reg m0 .rdi) := by
  have hf := he.fn (show 80 ≤ S by omega)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := he.opts
  have sm := fun i hi ↦ same_at he hM.body h1 h2 h3 (i := i) hi
  refine ⟨hM.body.callerBytes hf.pre (hM.rsp.trans (BitVec.add_zero _)) hS h1 fun _ _ ↦ not_inBlks_nil, h2, h3,
    h4.of_agree fun i hi ↦ sm i (by omega), h5.of_agree fun i hi ↦ ?_, fun i hi1 hi2 ↦ (sm i (by omega)).trans
      (h6 i hi1 hi2)⟩
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
  exact sm (8 + i) (by omega)

/-- The result's words through a stretch that leaves the function's own. -/
theorem file_keep {d d' : DataMem} (he : Entry rt S σ0 tb a m0)
    (hk : ∀ (a : BitVec 64) (n v : Nat), (∀ i < n, InBlks (wsO m0) (a + BitVec.ofNat 64 i)) → WordAt d a n v →
      WordAt d' a n v) (hr : FileRes d (reg m0 .rdi)) : FileRes d' (reg m0 .rdi) := by
  have hnw := he.out.1.1.2.1
  have h0 : ∀ i < 4, InBlks (wsO m0) (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨_, List.mem_cons_self, inRange_at hnw (by omega)⟩
  have h8 : ∀ i < 8, InBlks (wsO m0) (reg m0 .rdi + 8#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
    exact ⟨_, List.mem_cons_self, inRange_at hnw (by omega)⟩
  exact hr.imp (hk _ _ _ h0) fun ⟨h1, v, hv, h2⟩ ↦ ⟨hk _ _ _ h0 h1, v, hv, hk _ _ _ h8 h2⟩

omit [Kraken.Labels] in
/-- The count as a register's value. -/
theorem len_val (hn : len m0 + 1 < 2 ^ 63) : (BitVec.ofNat 64 (len m0 + 1)).toNat = len m0 + 1 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end

section
variable [Host] {rt : Runtime} {S S0 k : Nat} {σ0 σ : RtState} {tb a : BitVec 64} {m0 m : MachineData} {L : List Blk}
  {kr : List (Reg64 × BitVec 64)} {ret x y q : BitVec 64} {wins : List Blk} {st : MachineState}

/-- **The end**: the copy freed, the result written. -/
theorem fin (hfree : FreeSpec rt S0) (he : Entry rt S σ0 tb a m0) (hS : 80 + S0 ≤ S)
    (hM : M rt S σ0 m0 8 σ (blk m0 q) kr m) (hw : Wins (blk m0 q) wins) {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (hm : Match (EO m0 wins x y ret m) Sy st.data)
    (hB : Body rt σ0 [] (Wr S (wsO m0) m0) σ0.live m0 σ (blk m0 q) st.data)
    (hs : SameOutside m.dmem st.data.dmem (InLim (EO m0 wins x y ret m) lim))
    (hl : LimIn ((frm 80 m0, 80) :: (wsO m0 ++ wins)) lim) (ho : Spawn.limLow 80 lim = true)
    (hd : Sy.reg .rsp = some (.ptr 0 80)) (hpo : HashSet.poppedOk pu Sy = true) (hc : HashSet.keepsAll cs Sy = true)
    (hpc : st.pc = Int64.ofBitVec (Kraken.label! "free").toBitVec) (hdi : reg st.data .rdi = q)
    (hr : FileRes st.data.dmem (reg m0 .rdi)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hf := he.fn (show 80 ≤ S by omega)
  obtain ⟨g1, g2, g3, g4⟩ := hM.tail hf hw hm hs hl ho hd hpo hc (by decide +kernel)
  exact (free_tail hfree hf hB (.refl _) (by omega) g1 g2 g3 g4 (hpc.trans (Int64.ofBitVec_toBitVec _)) hdi
    (G' := fun p ↦ InRange (reg m0 .rdi) 16 p ∨ OsfG p) fun p hp ↦ (inBlks_cons hp).imp id inBlks_single.mp).mono
    fun st2 ⟨k1, k2, ⟨σ1, ef⟩, hk⟩ ↦ .inl ⟨k1, k2, σ1, ef, file_keep he hk hr⟩

/-- **After `open_c`.** -/
theorem from29 (hp : NativeRustcX64.Placed code k) (hfree : FreeSpec rt S0) (he : Entry rt S σ0 tb a m0) (hS : 80 + S0 ≤ S)
    (hn : len m0 + 1 < 2 ^ 63) (hpc : st.pc = Host.addrOf (k + 29))
    (hM : M rt S σ0 m0 8 σ (blk m0 q) (krc m0 q) st.data) (hr : FileRes st.data.dmem (reg m0 .rdi)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 80 ≤ S := by omega
  have hf := he.fn hS'
  have hL : (q, len m0 + 1) ∈ blk m0 q := List.mem_singleton_self _
  have hnw := (hM.body.at_.2.1.2.2 _ (hM.body.mem_live hL)).2.1
  have hw : Wins (blk m0 q) [(q, 1)] := by
    refine wins_one ?_ (by decide) fun i hi ↦ ⟨_, hL, inRange_at hnw (by omega)⟩
    unfold NoWrap at hnw ⊢
    omega
  obtain ⟨-, -, rbx, r12, -⟩ := hM.kr
  refine hf.step (vars := vo 0 0) (ret := 0) hp hM.body hw w29 ⟨trivial, trivial, trivial⟩ hpc
    (cutO_ok he hS' hM.body (win := some (q, 1))
      (allOf_append (body_ok hM) ⟨rbx.trans (BitVec.add_zero _).symm, trivial⟩) trivial) [(3, 0, 1)]
    ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
    ⟨fun st' hh hB hs ↦ ?_, fun st' hh hB hs ↦ ?_, trivial⟩ <;> obtain ⟨hm, hcd, hpc'⟩ := hh <;>
    dsimp only at hm hcd hpc'
  · have h1 := congrArg BitVec.toNat (r12.symm.trans (and64.symm.trans (of_decide_eq_true (eq64.symm.trans hcd.1))))
    rw [len_val hn] at h1
    exact absurd h1 (Nat.succ_ne_zero _)
  · -- The walk leaves the result.
    have hnwo := he.out.1.1.2.1
    have keep : ∀ (o n v : Nat), o + n ≤ 16 → WordAt st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) n v →
        WordAt st'.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) n v := fun o n v ho hv ↦ hv.of_agree fun i hi ↦
      hs _ fun hq ↦ by
        have hin : InBlks (wsO m0) (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
          rw [addr_add]
          exact ⟨_, List.mem_cons_self, inRange_at hnwo (by omega)⟩
        obtain ⟨w, hwm, b, sz, hb, k1, k2⟩ := hq
        rw [List.mem_singleton] at hwm
        subst hwm
        cases hb
        refine (hf.ws_byte hin).2.1 (hM.body.zone _ ⟨_, hL, ?_⟩)
        have hz := inRange_at hnw (Nat.succ_pos (len m0))
        have e : reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i = q + BitVec.ofNat 64 0 := by
          apply BitVec.eq_of_toNat_eq
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          simp only at k1 k2
          omega
        rw [e]
        exact hz
    refine fin hfree he hS hM hw hm hB hs ⟨⟨_, rfl, rfl⟩, trivial⟩ rfl rfl (by decide +kernel) (by decide +kernel) hpc'
      ((hm.regs .rdi (.ptr 3 0) rfl).trans (BitVec.add_zero _)) ?_
    have z : ∀ {n v : Nat} {d : DataMem}, WordAt d (reg m0 .rdi) n v ↔ WordAt d (reg m0 .rdi + BitVec.ofNat 64 0) n v :=
      fun {n v d} ↦ by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hr.imp (fun h ↦ z.mpr (keep 0 4 _ (by decide) (z.mp h))) fun ⟨h1, v, hv, h2⟩ ↦
      ⟨z.mpr (keep 0 4 _ (by decide) (z.mp h1)), v, hv, keep 8 8 _ (by decide) h2⟩

/-- **A stretch keeps the copy's zero byte.** -/
theorem zb_walk (hf : Fn rt S 80 σ0 [] (wsO m0) rsO m0)
    (hB : Body rt σ0 [] (Wr S (wsO m0) m0) σ0.live m0 σ (blk m0 q) m) {lim : List (Nat × Nat × Nat)}
    (hs : SameOutside m.dmem st.data.dmem (InLim (EO m0 [] x y ret m) lim))
    (hl : LimIn ((frm 80 m0, 80) :: (wsO m0 ++ [])) lim)
    (hz : m.dmem.get? (q + BitVec.ofNat 64 (len m0)) = some 0) :
    st.data.dmem.get? (q + BitVec.ofNat 64 (len m0)) = some 0 := by
  have hL : (q, len m0 + 1) ∈ blk m0 q := List.mem_singleton_self _
  have hnw := (hB.at_.2.1.2.2 _ (hB.mem_live hL)).2.1
  exact (hf.zone_keep (wins_nil (L := [])) hl hs (hB.zone _ ⟨_, hL, inRange_at hnw (Nat.lt_succ_self _)⟩)
    not_inBlks_nil).trans hz

/-- **The call of `open_c`.** -/
theorem from25 (hp : NativeRustcX64.Placed code k) (hop : OpenCSpec rt S0 tb) (hfree : FreeSpec rt S0) (he : Entry rt S σ0 tb a m0)
    (hS : 80 + S0 ≤ S) (hn : len m0 + 1 < 2 ^ 63) (hpc : st.pc = Host.addrOf (k + 25))
    (hM : M rt S σ0 m0 8 σ (blk m0 q) (krc m0 q ++ [(.r15, reg m0 .rcx)]) st.data)
    (hz : st.data.dmem.get? (q + BitVec.ofNat 64 (len m0)) = some 0) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 80 ≤ S := by omega
  have hf := he.fn hS'
  obtain ⟨rbp, r14, rbx, r12, r15, -⟩ := hM.kr
  have hcw : WordAt st.data.dmem (reg m0 .rcx) 8 a.toNat :=
    he.cellW.of_agree fun i hi ↦ same_at he hM.body he.cell he.cellN he.cellA hi
  refine PerfCores.ro_walk hp w25 (by decide +kernel) [.rdx] (by decide +kernel) hpc [(reg m0 .rcx, 8)]
    ⟨rfl, trivial⟩ rfl ⟨⟨hcw.1, he.cell.2.1⟩, trivial⟩ trivial trivial ⟨PerfCores.alias0 r15, trivial⟩
    ⟨fun st1 hr1 _ hs1 hk1 ↦ ?_, trivial⟩
  have hdx1 : reg st1.data .rdx = a := by
    refine (hr1 .rdx (.load 0 0 8) rfl).trans ?_
    have h0 : (Sym.load 0 0 8).eval (PerfCores.roE st.data [(reg m0 .rcx, 8)]) = BitVec.ofNat 64 a.toNat :=
      load_word (env := PerfCores.roE st.data [(reg m0 .rcx, 8)]) (r := 0) (off := 0) (n := 8)
        (BitVec.add_zero (reg m0 .rcx)) hcw
    rw [h0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hM1 : M rt S σ0 m0 8 σ (blk m0 q) (krc m0 q) st1.data := hM.kp hk1 rfl rfl
    ⟨(hk1.regs .rbp rfl).trans rbp, (hk1.regs .r14 rfl).trans r14, (hk1.regs .rbx rfl).trans rbx,
      (hk1.regs .r12 rfl).trans r12, trivial⟩
  refine hf.step (vars := vo 0 0) (ret := (Host.addrOf (k + 29)).toBitVec) hp hM1.body wins_nil w26 ⟨rfl, trivial⟩ hs1
    (cutO_ok he hS' hM1.body (win := none) (body_ok hM1) trivial) [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩
    (by decide +kernel) ⟨fun st' hh hB hs ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  obtain ⟨-, -, rbx1, r121, -⟩ := hM1.kr
  have hM2 : M rt S σ0 m0 0 σ (blk m0 q) (krc m0 q) st'.data := hM1.leaf hf wins_nil hm hB hs
    ⟨⟨_, rfl, rfl⟩, trivial⟩ (b := 40) rfl rfl rfl (by decide +kernel)
    ⟨(hm.regs .rbp (.ptr 0 72) rfl).trans (ptr_frm 72), (hm.regs .r14 (.ptr 1 0) rfl).trans (BitVec.add_zero _),
      (hm.regs .rbx (.reg .rbx) rfl).trans rbx1, (hm.regs .r12 (.reg .r12) rfl).trans r121, trivial⟩
  have hrsp := hM2.rsp.trans (BitVec.add_zero _)
  have hz2 := zb_walk hf hM1.body hs ⟨⟨_, rfl, rfl⟩, trivial⟩ (by rw [hk1.mem]; exact hz)
  have hdi : reg st'.data .rdi = reg m0 .rdi := (hm.regs .rdi (.ptr 1 0) rfl).trans (BitVec.add_zero _)
  have hsi : reg st'.data .rsi = q := (hm.regs .rsi (.reg .rbx) rfl).trans rbx1
  have hdx : reg st'.data .rdx = a := (hm.regs .rdx (.reg .rdx) rfl).trans hdx1
  have hL : (q, len m0 + 1) ∈ blk m0 q := List.mem_singleton_self _
  have hcb := hB.blk hf.pre hf.take_off hrsp hS hL
  refine Eventually.bind (TopoOrOut.call (hop σ) hpc'.1 ⟨hM2.io he.io (fun _ hp ↦ ws_named he hp) hf hS (by decide),
    by rw [hdi]; exact ⟨⟨hB.callerBytes hf.pre hrsp hS he.out.1.1 fun _ _ ↦ not_inBlks_nil, he.out.1.2⟩, he.out.2⟩,
    by rw [hdi, hdx]; exact opts_ok he hS hM2, len m0, by
      rw [hsi]
      exact ⟨hcb, fun i hi ↦ zone_named he (hB.zone _ ⟨_, hL, inRange_at hcb.2.1 hi⟩), hz2⟩⟩) fun st2 hc ↦ ?_
  rcases hc with ⟨h1, h2, σ1, ef, hr⟩ | hc
  rotate_left
  · exact .done _ (.inr hc)
  rw [hdi] at ef hr
  have hin : ∀ p, InRange (reg m0 .rdi) 16 p ∨ OsfG p → InBlks (wsO m0) p := fun p hp ↦
    hp.elim (fun hp ↦ ⟨_, List.mem_cons_self, hp⟩) fun hp ↦ ⟨(osF, 8), by simp, hp⟩
  exact from29 hp hfree he hS hn (h1.trans hpc'.2) (hM2.call hf ef h2 hS (L' := blk m0 q) (.refl _)
    (fun p hp ↦ .inl (.inr (hin p hp))) (fun o _ ho hp ↦ (hf.ws_byte (hin _ hp)).2.2 (hf.frm_scr ho)) (b := 40) rfl rfl
    rfl) hr

/-- `CString::new`'s result in the frame. -/
def GotC (m0 : MachineData) (q : BitVec 64) (d : DataMem) : Prop :=
  WordAt d (frm 80 m0 + BitVec.ofNat 64 16) 8 q.toNat ∧
    ((WordAt d (frm 80 m0 + BitVec.ofNat 64 8) 8 (2 ^ 64 - 1) ∧
        WordAt d (frm 80 m0 + BitVec.ofNat 64 24) 8 (len m0 + 1) ∧ d.get? (q + BitVec.ofNat 64 (len m0)) = some 0) ∨
      WordAt d (frm 80 m0 + BitVec.ofNat 64 8) 8 (len m0 + 1))

/-- **After `CString::new`.** -/
theorem from12 (hp : NativeRustcX64.Placed code k) (hop : OpenCSpec rt S0 tb) (hfree : FreeSpec rt S0) (he : Entry rt S σ0 tb a m0)
    (hS : 80 + S0 ≤ S) (hn : len m0 + 1 < 2 ^ 63) (hpc : st.pc = Host.addrOf (k + 12))
    (hM : M rt S σ0 m0 8 σ (blk m0 q) [(.r15, reg m0 .rcx)] st.data) (hr : GotC m0 q st.data.dmem) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 80 ≤ S := by omega
  have hf := he.fn hS'
  have hv := len_val hn
  obtain ⟨-, -, r15, -⟩ := hM.kr
  obtain ⟨hq, ⟨ht, hl, hz⟩ | ht⟩ := hr
  · refine hf.step (vars := vo q (BitVec.ofNat 64 (len m0 + 1))) (ret := 0) hp hM.body wins_nil w12
      ⟨trivial, trivial⟩ hpc
      (cutO_ok he hS' hM.body (win := none) (body_ok hM) ⟨⟨_, _, rfl, rfl, by rw [lit_nat (by decide)]; exact ht⟩,
        ⟨_, q, rfl, rfl, hq⟩, ⟨_, BitVec.ofNat 64 (len m0 + 1), rfl, rfl, by rw [hv]; exact hl⟩, trivial⟩)
      [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st' hh hB hs ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc'⟩ := hh
    dsimp only at hm hpc'
    exact from25 hp hop hfree he hS hn hpc' (hM.leaf hf wins_nil hm hB hs ⟨⟨_, rfl, rfl⟩, trivial⟩ (b := 40) rfl rfl rfl
      (by decide +kernel) ⟨(hm.regs .rbp (.ptr 0 72) rfl).trans (ptr_frm 72),
        (hm.regs .r14 (.ptr 1 0) rfl).trans (BitVec.add_zero _), hm.regs .rbx (.var 1) rfl, hm.regs .r12 (.var 2) rfl,
        (hm.regs .r15 (.reg .r15) rfl).trans r15, trivial⟩) (zb_walk hf hM.body hs ⟨⟨_, rfl, rfl⟩, trivial⟩ hz)
  · -- A zero byte in the path.
    refine hf.step (vars := vo q (BitVec.ofNat 64 (len m0 + 1))) (ret := 0) hp hM.body wins_nil w12e
      ⟨trivial, trivial, trivial, trivial⟩ hpc (cutO_ok he hS' hM.body (win := none) (body_ok hM)
        ⟨⟨_, BitVec.ofNat 64 (len m0 + 1), rfl, rfl, by rw [hv]; exact ht⟩, ⟨_, q, rfl, rfl, hq⟩, trivial⟩)
      [(0, 0, 8), (1, 0, 16)] ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
      ⟨fun st' hh hB hs ↦ ?_, fun st' hh hB hs ↦ ?_, fun st' hh hB hs ↦ ?_, trivial⟩ <;>
      obtain ⟨hm, hcd, hpc'⟩ := hh <;> dsimp only at hm hcd hpc'
    · have h1 := congrArg BitVec.toNat (of_eq (a := .var 2) (b := .lit 18446744073709551615)
        (cond_of hcd (by decide +kernel)))
      rw [lit_nat (by decide)] at h1
      have h1 : (BitVec.ofNat 64 (len m0 + 1)).toNat = _ := h1
      omega
    · have h1 := congrArg BitVec.toNat (and64.symm.trans (of_eq (a := .bin .and .W64 (.var 2) (.var 2)) (b := .lit 0)
        (cond_of hcd (by decide +kernel))))
      rw [lit_nat (by decide)] at h1
      have h1 : (BitVec.ofNat 64 (len m0 + 1)).toNat = _ := h1
      omega
    · have hmsg : IoErrOk (Kraken.label! nulMsgLabel).toBitVec := by
        have := (io_img he.io).2.2.2.2.2.2.1 nulMsgLabel (by simp [topoMessages, nulMsgLabel])
        unfold IoErrOk
        omega
      have w4 := word_written hm (r := 1) (o := 0) (n := 4) (b := reg m0 .rdi) (sz := 16) rfl (by decide) (v := .lit 1)
        (by decide +kernel) (by rw [lit_nat (by decide)]; decide)
      rw [lit_nat (by decide), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w4
      exact fin hfree he hS hM wins_nil hm hB hs ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ rfl rfl (by decide +kernel)
        (by decide +kernel) hpc' (hm.regs .rdi (.var 1) rfl) (.inr ⟨w4, _, hmsg,
          out_word hm (r := 1) (sz := 16) (o := 8) rfl (by decide) (.label nulMsgLabel) (by decide +kernel)⟩)

/-- **`run_with_cstr_allocating::<File>` meets its contract**, with 80 bytes of stack besides its calls' `S0`. -/
theorem cstr_open_spec (hp : NativeRustcX64.Placed code k) (hcn : CStrNewSpec rt S0) (hop : OpenCSpec rt S0 tb)
    (hfree : FreeSpec rt S0) (hS : 80 + S0 ≤ S) : CStrOpenSpec rt S tb := by
  rintro σ0 a m0 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rw [show Kraken.label! cstrOpenLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have he : Entry rt S σ0 tb a m0 := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hS' : 80 ≤ S := by omega
  have hf := he.fn hS'
  have hB0 : Body rt σ0 [] (Wr S (wsO m0) m0) σ0.live m0 σ0 [] m0 := Body.start hf.pre (.refl _)
  refine hf.step (st := ⟨m0, Host.addrOf (k + 0)⟩) (vars := vo 0 0) (ret := (Host.addrOf (k + 12)).toBitVec) hp hB0
    wins_nil wEntry ⟨rfl, trivial⟩ rfl (cutO_ok he hS' hB0 (win := none)
      ⟨((ptr_frm 80).trans (frm_top 80 m0)).symm, (BitVec.add_zero _).symm, trivial⟩ trivial) [(0, 0, 80)]
    ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st' hh hB hs ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have hM1 : M rt S σ0 m0 0 σ0 [] [(.r15, reg m0 .rcx)] st'.data := Md.start hf hB0 wins_nil h1.1.1.2.1 hm hB hs
    ⟨⟨_, rfl, rfl⟩, trivial⟩ rfl rfl (by decide +kernel) (by decide +kernel)
    ⟨(hm.regs .rbp (.ptr 0 72) rfl).trans (ptr_frm 72), (hm.regs .r14 (.ptr 1 0) rfl).trans (BitVec.add_zero _),
      hm.regs .r15 (.reg .rcx) rfl, trivial⟩
  have hrsp := hM1.rsp.trans (BitVec.add_zero _)
  have hdi : reg st'.data .rdi = frm 80 m0 + BitVec.ofNat 64 8 := (hm.regs .rdi (.ptr 0 8) rfl).trans (ptr_frm 8)
  have hsi : reg st'.data .rsi = reg m0 .rsi := hm.regs .rsi (.reg .rsi) rfl
  have hdx : reg st'.data .rdx = reg m0 .rdx := hm.regs .rdx (.reg .rdx) rfl
  have cb : ∀ {a : BitVec 64} {n : Nat}, CallerBytes σ0 S m0 a n → CallerBytes σ0 S0 st'.data a n := fun hc ↦
    hB.callerBytes hf.pre hrsp hS hc fun _ _ ↦ not_inBlks_nil
  refine Eventually.bind (TopoOrStop.call (hcn σ0) hpc'.1 ⟨hM1.callOk hf hS (by decide) (L' := []) (.refl _),
    by rw [hdi]; exact (hf.frm_out hB hrsp hS (by decide) (by decide)).1, by rw [hsi, hdx]; exact cb h4,
    by rw [hdx]; exact Nat.le_trans (by decide) h3,
    cb (io_img_rs h1 (List.mem_append_right _ (List.mem_map.mpr ⟨(cstrNewPool, 16), List.mem_append_right _ (by
      simp [topoImageCallees, cstrNewPool]), rfl⟩)) (Nat.zero_lt_succ _)).1,
    (io_img h1).2.2.2.2.1 cstrNewPool (by simp [topoAligned16, cstrNewPool])⟩) fun st2 hc ↦ ?_
  rcases hc with ⟨k1, k2, σ1, q, ef, hn, k8, hr⟩ | hc
  rotate_left
  · exact .done _ (.inr hc)
  rw [hdi, hdx] at ef hr
  rw [hdi, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at k8
  rw [hdx] at hn
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add] at hr
  exact from12 hp hop hfree he hS hn (k1.trans hpc'.2) (hM1.call hf ef k2 hS (L' := []) (.refl _)
    (fun p hp ↦ .inl (hf.frm_wr (by decide) hp)) (fun o o1 o2 ↦ hf.frm_off (by decide) o2 (.inr (by omega))) (b := 40)
    rfl rfl rfl) ⟨k8, hr⟩

#guard_axioms cstr_open_spec

end

end

end ProverAsm.Runtime.Topo.Stat.CStrOpen
